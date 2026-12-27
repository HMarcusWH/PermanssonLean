"""Shared structural comparisons for independent receipt checkers."""


def same_json(actual, expected):
    """Match nested JSON by type and value, including Boolean and integer leaves."""
    if type(actual) is not type(expected):
        return False
    if type(expected) is list:
        return len(actual) == len(expected) and all(same_json(x, y) for x, y in zip(actual, expected))
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(same_json(actual[k], v) for k, v in expected.items())
    return actual == expected
