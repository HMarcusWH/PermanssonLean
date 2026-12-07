"""Research-only literal residence event contract; no solver or proof status.

The word contains the INITIAL target observation and each physical successor.
It is not the controller's noisy observation word. The time-zero convention
is fixed, and T + m is the number of transitions. All input is neutral.
"""

MAX_TRANSITIONS = 6
MODES = ("retryable", "first_entry")


def evaluate(mode, deadline, duration, word):
    if type(mode) is not str or mode not in MODES:
        raise ValueError("unsupported residence mode")
    if (type(deadline) is not int or type(duration) is not int or
            deadline < 0 or duration < 0 or deadline + duration > MAX_TRANSITIONS):
        raise ValueError("invalid bounded residence horizon")
    if (type(word) not in (list, tuple) or len(word) != deadline + duration + 1 or
            any(type(x) is not bool for x in word)):
        raise ValueError("expected complete Boolean physical word including time zero")
    streak = 0
    for t, target in enumerate(word):
        if target:
            if streak == 0 and t > deadline:
                return False
            streak += 1
            if streak == duration + 1:
                return True
        else:
            if mode == "first_entry" and streak:
                return False
            streak = 0
    return False


def check_trace(mode, deadline, duration, word, claimed):
    if type(claimed) is not bool:
        raise ValueError("expected Boolean claim")
    return evaluate(mode, deadline, duration, word) is claimed
