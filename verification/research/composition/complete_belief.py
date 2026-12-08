"""Receiving-side binding for the bounded observe-first application provider."""
from fractions import Fraction

from permansson_app.engines.belief_tree import parse_belief_tree, propose_belief_tree
from permansson_app.errors import AppError
from permansson_app.identity import rational_text
from permansson_app.receipts.belief_tree import check_belief_tree

from .belief_feasibility import FiniteProblem, analyze
from .contracts import digest, require


def finite_problem(problem):
    """The total array uses identity rows off menu. Admitted policies never use them."""
    model = problem.model
    states = problem.states
    matrices = []
    for action in model.actions:
        matrix = []
        for source in states:
            s, x = source
            if action in model.feasible[source]:
                row = tuple(model.P[s, x, action][model.world.index(xp)]
                            * model.U[s, x, action, xp][model.strategic.index(sp)]
                            for sp, xp in states)
            else:
                row = tuple(Fraction(dest == source) for dest in states)
            matrix.append(row)
        matrices.append(tuple(matrix))
    return FiniteProblem(problem.prior, tuple(matrices),
                         tuple(problem.likelihoods[model.world.index(x)] for _, x in states),
                         tuple(tuple(model.actions.index(a) for a in model.feasible[z])
                               for z in states), problem.terminal_rewards, problem.horizon)


def propose_complete(request):
    try:
        return propose_belief_tree(request)
    except AppError as exc:
        if exc.code != 'BELIEF_TREE_COMMON_MENU':
            raise
        return None


def check_complete(request, provider):
    """Check the absent case independently; check every selected law entry when present."""
    problem = parse_belief_tree(request)
    try:
        result = analyze(finite_problem(problem))
    except ValueError as exc:
        raise AppError('COMPOSITION_CONTRACT', str(exc)) from exc
    expected = {k: rational_text(result[k]) if result[k] is not None else None
                for k in ('optimum', 'blind', 'gain')}
    if provider is None:
        require(expected['optimum'] is None and expected['blind'] is None,
                'absent receipt for feasible controller')
        law = None
    else:
        check_belief_tree(request, provider)
        actual = (provider['optimal_expected_terminal_reward'],
                  provider['best_blind_action_sequence_reward'], provider['value_of_observation_history'])
        require(actual == (expected['optimum'], expected['blind'], expected['gain']),
                'complete value disagreement')
        law = provider['terminal_joint_law']
    return {'source_model': problem.model.semantic_id(), 'request_sha256': digest(request),
            'provider_sha256': digest(provider) if provider is not None else None,
            **expected, 'selected_terminal_law': law}
