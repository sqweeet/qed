# Chess

A chess engine that speaks UCI, so any chess program can play against it.

```sh
qedc build examples/chess/main.qed -o chess
./chess                 # UCI on standard input
./chess perft 5         # count all games of 5 moves: 4865609
./chess bench 6         # search a few fixed positions
qedc test examples/chess/search.qed
```

| File | Contents |
| --- | --- |
| `bits.qed` | Sets of squares in one integer. Passes `--strict`. |
| `tables.qed` | Attack tables; magic numbers for rooks and bishops |
| `position.qed` | The board, FEN, playing and taking back moves, hashing |
| `moves.qed` | Legal moves only, including pins and en passant |
| `eval.qed` | Material and piece-square tables |
| `search.qed` | Alpha-beta with a transposition table, null moves and quiet search |

The tests compare the move counts of six positions with the [published perft results](https://www.chessprogramming.org/Perft_Results).

The engine is small: it has no opening book and no endgame tables. Null moves can miss a zugzwang.
