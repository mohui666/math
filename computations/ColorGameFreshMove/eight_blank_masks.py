"""Recompute the eleven-vertex witness with a mask of legal colors per blank.

The last entry corresponds to vertex 10. The precolored vertices 7, 8, 9
are absorbed into the eight initial masks. Bit j represents old color j,
and bit 3 represents the newly added color.
"""
from functools import cache


BLANK_EDGES = (
    (0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6),
    (2, 5), (3, 6), (4, 6), (5, 6), (0, 7), (2, 7),
)
OLD_MASKS = (3, 3, 3, 2, 3, 3, 4, 3)
COLORED = -1


def play(position, vertex, color_bit):
    updated = list(position)
    updated[vertex] = COLORED
    for left, right in BLANK_EDGES:
        if vertex == left:
            neighbor = right
        elif vertex == right:
            neighbor = left
        else:
            continue
        if updated[neighbor] != COLORED:
            updated[neighbor] &= ~color_bit
    return tuple(updated)


@cache
def alice_wins(position, alice_turn):
    if 0 in position:
        return False
    if all(mask == COLORED for mask in position):
        return True
    for vertex, mask in enumerate(position):
        if mask == COLORED:
            continue
        while mask:
            color_bit = mask & -mask
            mask ^= color_bit
            outcome = alice_wins(play(position, vertex, color_bit), not alice_turn)
            if outcome == alice_turn:
                return outcome
    return not alice_turn


if __name__ == '__main__':
    four_colors = tuple(mask | 8 for mask in OLD_MASKS)
    fresh = play(four_colors, 6, 8)
    assert alice_wins(OLD_MASKS, False)
    assert not alice_wins(fresh, True)
    print('Eleven vertices, eight blanks: Alice wins before and loses after the fresh move.')
