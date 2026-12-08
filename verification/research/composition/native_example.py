"""Emit the integrated neutral fixture from the repository's R3/R4 sources."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / 'apps/permansson/application-successor/src'))

from . import approx_quotient_contracts as quotient
from .native_graph import REQUEST


def example():
    old = json.loads((HERE / 'quotient_fixtures.json').read_bytes())['nontrivial']
    coarse = json.loads((HERE / 'coarse_cq1_fixtures.json').read_bytes())['nontrivial']
    model = coarse['k0']
    states = [(s, x) for s in model['states']['strategic'] for x in model['states']['world']]
    target = list(states[0])
    belief = {'format': 'Permansson.App.FiniteBeliefTreeRequest.v1', 'model': model,
              'horizon': 2, 'observations': ['read', 'other', 'impossible'],
              'prior': [{'s': s, 'x': x, 'mass': '1' if (s, x) == states[0] else '0'} for s, x in states],
              'likelihoods': [{'x': x, 'weights': {'read': '1/2', 'other': '1/2', 'impossible': '0'}}
                              for x in model['states']['world']],
              'terminal_rewards': [{'s': s, 'x': x, 'value': '1' if [s, x] == target else '-1'}
                                   for s, x in states]}
    return {'format': REQUEST, 'coarse_role': 'k0',
            'quotient': {'format': quotient.REQUEST, 'registry': quotient.REGISTRY, 'scope': quotient.SCOPE,
                         'upstream_request': old['upstream_request'], 'quotient': old['quotient'],
                         'coarse_models': coarse}, 'belief': belief,
            'residence': {'target_states': [target], 'deadline': 1, 'duration': 1}}


if __name__ == '__main__':
    print(json.dumps(example(), ensure_ascii=False))
