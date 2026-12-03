import pytest

from gaimua import outcome


def test_six_tags_closed() -> None:
    assert outcome.TAGS == ("Success", "Counterexample", "Rejection", "Unknown", "Timeout", "InternalFailure")
    classes = [
        outcome.Success,
        outcome.Counterexample,
        outcome.Rejection,
        outcome.Unknown,
        outcome.Timeout,
        outcome.InternalFailure,
    ]
    assert tuple(c.tag for c in classes) == outcome.TAGS


def test_round_trip_and_unknown_tag() -> None:
    assert outcome.from_wire({"tag": "Rejection", "code": "F-X", "detail": "d"}) == outcome.Rejection("F-X", "d")
    assert outcome.from_wire({"tag": "Unknown", "reason": "r"}) != outcome.Rejection("r", "")
    with pytest.raises(ValueError, match="not an outcome tag"):
        outcome.from_wire({"tag": "Maybe"})
