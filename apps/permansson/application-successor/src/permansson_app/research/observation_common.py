"""Bounded input contracts shared by the observation producers and checkers."""

from math import lcm

from ..finite_world import exact_ratio


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _fields(obj, keys):
    _require(type(obj) is dict and set(obj) == set(keys.split()), "unexpected observation fields")


def _array(xs, maximum, minimum=1):
    _require(type(xs) is list and minimum <= len(xs) <= maximum, "array outside dimension bound")
    return xs


def _fixed(xs, size):
    return _array(xs, size, size)


def _index(i, size):
    _require(type(i) is int and 0 <= i < size, "index outside declared carrier")
    return i


class _Numbers:
    """Bound intermediate precision as well as the size of each input."""

    def __init__(self):
        self.denominator = 1

    def __call__(self, value, probability=False):
        x = exact_ratio(value, probability=probability)
        self.denominator = lcm(self.denominator, x.denominator)
        _require(abs(x) <= 10**6 and self.denominator.bit_length() <= 256,
                 "magnitude or common denominator outside observation budget")
        return x

    def law(self, xs, n=None):
        row = [self(x, True) for x in (_fixed(xs, n) if n else _array(xs, 8))]
        _require(sum(row) == 1, "probability row must sum to one")
        return row


def _keys(data, q):
    initial = q.law(data["initial"])
    keys = [_index(k, len(initial)) for k in _fixed(data["keys"], len(initial))]
    _require(set(keys) == set(range(max(keys) + 1)), "key indices must be consecutive from zero")
    return initial, keys


def fibres(data):
    _fields(data, "initial keys legal rewards")
    q = _Numbers()
    initial, keys = _keys(data, q)
    masks = _fixed(data["legal"], len(keys))
    count = len(_array(masks[0], 8))
    for row in masks:
        _require(all(type(b) is bool for b in _fixed(row, count)), "legal entries must be Boolean")
    rewards = [[q(x) for x in _fixed(row, count)]
               for row in _fixed(data["rewards"], len(keys))]
    return initial, keys, masks, rewards


def autonomous(data):
    _fields(data, "initial keys transitions")
    q = _Numbers()
    initial, keys = _keys(data, q)
    raw = _fixed(data["transitions"], len(initial))
    actions = len(_array(raw[0], 8))
    rows = [[None if r is None else q.law(r, len(keys)) for r in _fixed(block, actions)]
            for block in raw]
    _require(all(any(r is not None for r in block) for block in rows), "state without a legal action")
    return initial, keys, rows


def word(data):
    _fields(data, "chronology prior steps")
    _require(data["chronology"] == "action_transition_observation", "transition-first chronology required")
    q = _Numbers()
    prior = q.law(data["prior"])
    n = len(prior)
    actions = observations = None
    steps = []
    for entry in _array(data["steps"], 12, 0):
        _fields(entry, "action policy transition sensor observed")
        pi = q.law(entry["policy"], actions)
        actions = len(pi)
        action = _index(entry["action"], actions)
        trans = [q.law(row, n) for row in _fixed(entry["transition"], n)]
        sensor = []
        for row in _fixed(entry["sensor"], n):
            sensor.append(q.law(row, observations))
            observations = len(sensor[-1])
        obs = _index(entry["observed"], observations)
        steps.append((pi[action], trans, sensor, obs))
    return prior, steps


def _model(data, q):
    _fields(data, "covariates assignment mediator_noise outcome_noise mediator outcome")
    p = q.law(data["covariates"])
    n = len(p)
    _require(n <= 4, "at most four covariates")

    def laws(field):
        raw = _fixed(data[field], n)
        size = len(_array(raw[0], 4))
        return [q.law(row, size) for row in raw]

    assignment, u, v = map(laws, ("assignment", "mediator_noise", "outcome_noise"))
    nt = len(assignment[0])
    raw = _fixed(data["outcome"], n)
    nm = len(_array(_fixed(raw[0], nt)[0], 4))
    g = [[[[q(x) for x in _fixed(response, len(v[0]))] for response in _fixed(block, nm)]
          for block in _fixed(group, nt)] for group in raw]
    m = [[[_index(i, nm) for i in _fixed(row, len(u[0]))] for row in _fixed(group, nt)]
         for group in _fixed(data["mediator"], n)]
    return p, assignment, u, v, m, g


def mediation(data):
    _fields(data, "model pairs")
    model = _model(data["model"], _Numbers())
    nt = len(model[1][0])
    pairs = [tuple(_index(i, nt) for i in _fixed(pair, 2)) for pair in _array(data["pairs"], nt**2)]
    _require(len(set(pairs)) == len(pairs), "duplicate treatment pair")
    return model, pairs


def joint(data):
    _fields(data, "left right treatment mediator")
    q = _Numbers()
    left, right = _model(data["left"], q), _model(data["right"], q)

    def shape(model):
        return len(model[0]), len(model[1][0]), len(model[-1][0][0])

    _require(shape(left) == shape(right), "observable carrier mismatch")
    _, nt, nm = shape(left)
    return left, right, _index(data["treatment"], nt), _index(data["mediator"], nm)


def completion(data):
    _fields(data, "days channels")
    days = data["days"]
    _require(type(days) is int and days in (7, 28, 30, 90), "unregistered window length")
    q = _Numbers()
    channels = []
    for channel in _array(data["channels"], 16):
        entries = []
        for entry in _fixed(channel, days):
            cover, score = _fixed(entry, 2)
            weight = q(cover, True)
            _require((score is None) == (weight == 0), "null score required exactly at zero coverage")
            entries.append((weight, q(score, True) if weight else None))
        channels.append(entries)
    return channels


def thinning(data):
    _fields(data, "exposure candidates reference")
    q = _Numbers()
    d = q(data["exposure"])
    _require(d > 0, "positive exposure required")
    cases = []
    for pair in _array(data["candidates"], 32):
        rate, retention = _fixed(pair, 2)
        r, s = q(rate), q(retention, True)
        _require(r >= 0 and s > 0, "nonnegative rate and positive retention required")
        cases.append((r, s))
    return d, cases, _index(data["reference"], len(cases))


def reserve(data):
    _fields(data, "initial tau delta memory_weight world_coefficients actions")
    q = _Numbers()
    initial = tuple(q(x, True) for x in _fixed(data["initial"], 3))
    tau = q(data["tau"])
    _require(tau >= 0, "tau must be nonnegative")
    coeff = [q(x) for x in _fixed(data["world_coefficients"], 4)]
    actions = [q(x, True) for x in _array(data["actions"], 12)]
    return initial, tau, q(data["delta"], True), q(data["memory_weight"], True), coeff, actions


def device(data):
    _fields(data, "joint transition")
    q = _Numbers()
    raw = _array(data["joint"], 4)
    nr = len(_array(raw[0], 4))
    nc = len(_array(raw[0][0], 4))
    joint = [[[q(x, True) for x in _fixed(row, nc)] for row in _fixed(block, nr)] for block in raw]
    _require(all(sum(map(sum, block)) == 1 for block in joint), "invalid joint action law")
    kernel = [[[q.law(row, len(raw)) for row in _fixed(rows, nc)] for rows in _fixed(block, nr)]
              for block in _fixed(data["transition"], len(raw))]
    return joint, kernel


def alpha(data):
    _fields(data, "chronology prior steps terminal")
    _require(data["chronology"] == "action_transition_observation", "transition-first chronology required")
    q = _Numbers()
    prior = q.law(_array(data["prior"], 4))
    n = len(prior)
    terminal = [q(x) for x in _fixed(data["terminal"], n)]
    steps = []
    actions = observations = None
    size = layers = nodes = 1
    for stage in _array(data["steps"], 5, 0):
        _fields(stage, "transition sensor")
        if actions is None:
            actions = len(_array(stage["transition"], 4))
        transition = [[q.law(row, n) for row in _fixed(block, n)]
                      for block in _fixed(stage["transition"], actions)]
        sensor = []
        for block in _fixed(stage["sensor"], actions):
            rows = _fixed(block, n)
            if observations is None:
                observations = len(_array(rows[0], 4))
            sensor.append([q.law(row, observations) for row in rows])
        # Include every continuation assignment, even on impossible observations.
        size = actions * size**observations
        layers += size
        nodes = 1 + observations * nodes
        _require(layers <= 512 and nodes <= 256, "alpha envelope or replay exceeds tree budget")
        steps.append((transition, sensor))
    # All plan vectors are serialized, including ties and dominated plans.
    _require(q.denominator.bit_length() <= 96, "alpha common denominator exceeds 96 bits")
    return prior, steps, terminal
