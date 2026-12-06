# Multi-user security of SPHINCS-style signatures: Lean 4 formalization

**Note. Most of the Lean code here is not human reviewed yet. Take with a grain of salt. No guarantees are made.**

Strong unforgeability among `N` users, without corruption, for the leanSphincs constructions of
[sphincs.art](https://sphincs.art) in the random-oracle model. The aim is to compare the security
level among `N` users of its two few-time signatures: FORS and the two-level forest of WOTS keys.
Built on [VCVio](https://github.com/Verified-zkEVM/VCVio).

## The result

For every valid shape of the key, with FORS or with the forest (of at least two trees), an
adversary among `N` users that asks every user for at most `r` signatures and makes at most
`qH` hash calls (its own and those of the verification of its forgery) wins with probability
at most

```
qH · (coverMax + 6 / 2^128 + 2 N / 2^256) + N (N - 1) / 2 · (2^(h + 36) + 4 qH) / 2^256
```

(`fors_unforgeable`, `forest_unforgeable` in `Statements/Theorems/Unforgeability.lean`), `h`
the total height of the key. `coverMax` is the expected largest fraction of digests that the
`r` signatures of one of the `N` keys cover; it is the only term that depends on the few-time
signature, on the pruning and on the number of signatures. Certified upper bounds on it, for
keys of height 24, are in `Statements/Theorems/Comparison.lean`.

Two users may have the same 128-bit parameter; the last term is what this costs. With
probability `N (N - 1) / 2 / 2^128` two users do, and then a hash call can meet a hash of both
(`4 qH / 2^128`), or the two keys could agree in one of their hashes (`2^(h + 36) / 2^128`).
The second part does not depend on the adversary: the proof replaces the hashes of the keys by
independent labels, which asks that two users with the same parameter hash different inputs
everywhere. It counts every hash of a key, most of them the `2^32` encodings of every WOTS+C
key, whether or not a signer computes them.

The scheme is also complete: a signature that the signer returns always verifies, and the
signer returns `⊥` to some request with probability at most `completenessError`
(`Statements/Completeness.lean`), for every number of users and every adversary, whatever its
numbers of requests and hash calls (`fors_complete`, `forest_complete` in
`Statements/Theorems/Completeness.lean`). Under the two codes of sphincs.art this is at most
`2^-245000` for a key that keeps every index and at most `2^-64000` when at most 16 levels are
pruned. The bound counts every walk of randomizers that a signer could take, so it says nothing
for a key with 23 or more pruned levels.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.34.0`, VCVio pinned in `lakefile.toml`. The numeric certificates
are checked by the kernel (`decide +kernel`) and take about twenty minutes; the largest needs
about 5 GB of memory.

## Layout

* `Sphincs/Model/` — the security notions:
  `SignatureScheme.lean` (key generation, signing, verification),
  `RandomOracleModel.lean` (one shared hash oracle, cost per call),
  `MultiUserUnforgeability.lean` (MU-SUF-CMA: `N` users, no corruption),
  `Completeness.lean` (the scheme fails if a signing request is answered by `⊥` or by a
  signature that does not verify; the two are reported separately).
* `Sphincs/Scheme/LeanSphincs/` — the construction:
  `Parameters.lean`, `Types.lean`, `Hashing.lean` (the input formats of the one hash function),
  `WotsC.lean`, `Merkle.lean` (the trees of the hypertree, pruning),
  `FewTime.lean` with its two instances `Fors.lean` and `Forest.lean`,
  `Scheme.lean` (the signature scheme).
* `Sphincs/Statements/` — what is proved:
  `Cover.lean` (covered digests; `coverMax`, the expected largest covered fraction among `N`
  users), `Unforgeability.lean` (`forgeryBound`, the bound on the advantage from `coverMax`),
  `Completeness.lean` (`completenessError`, the bound on the failures of the signer),
  `Theorems/` (the theorems, each with its axioms pinned: `Unforgeability.lean`: strong
  unforgeability among `N` users for every valid key, with FORS and with the forest, and for
  the keys of height 24 from the certified bounds on `coverMax`; `ForsCover.lean` and
  `ForestCover.lean` for each few-time signature at its own number of signatures,
  `Comparison.lean` for both at the same number, with the tables side by side;
  `Correctness.lean`: the signatures of the signer verify, under every hash function and in
  the random-oracle game; `Completeness.lean`: the completeness error, for every valid key and
  in numbers).
* `Sphincs/Proof/` — the proofs:
  `Infrastructure/` (averages, means, potentials; `Handlers.lean` for oracle handlers that are
  stacked or that correspond step by step; and three tools for the random oracle:
  `Eager.lean` draws its answers on a finite set of inputs in advance, `Program.lean` replaces
  the hashes of a hash structure by independent uniform labels, `Hidden.lean` bounds what a
  computation gains from a uniform table that it reaches only by revealing and guessing
  entries),
  `Simulator/` (a simulator for a graph of hashes whose values are the entries of a hidden
  table: `Basic.lean` defines it, it answers the hash of a node from the table after guessing
  the entries that the input claims; `Table.lean` and `Exact.lean` show that with a fixed table
  it is the oracle that answers every node by its label, `Lazy.lean` computes its steps when
  the table is sampled lazily, `Bound.lean` bounds an event with the labelled oracle by an
  event and the cost of the guesses with the lazy simulator, `Invariant.lean` shows what stays
  hidden as long as a program reveals public entries only, `RevealLaw.lean` shows that a
  program that only reveals returns what it returns with a uniform table, `Build.lean` obtains
  such a graph from the way the input of every node is built from the table),
  `Cover/` (the cover game, the bound on `coverMax` from the moments of the levels of an
  instance, and its evaluation for both few-time signatures: `Fors*.lean` for FORS;
  `Compose.lean`, `Packed.lean`, `Grid.lean` and `Forest*.lean` for the forest, whose moments
  are composed from those of one WOTS key),
  `Correctness/` (the scheme under one hash function: `Eval.lean` for the value of an
  algorithm, then one file per part of the scheme; a signature of the signer verifies),
  `Completeness/` (from the random-oracle game to one hash function: `Agrees.lean` and
  `Algorithms.lean` show that every algorithm is one program of hash calls, in the game and
  under a hash function, so that it returns its value under the hash function that answers the
  oracle; `Game.lean` shows that no signature of the signing oracle is rejected. The signer
  does not return `⊥`: `Search.lean` names the two properties of a hash function under which
  both searches of the signer succeed for every key and message, `Table.lean` shows that a run
  with a table drawn in advance is a run under one hash function, `Independent.lean` and
  `Rare.lean` bound the tables without the two properties, `Abort.lean` puts this together,
  `Codewords.lean` counts the codewords of WOTS+C and `Numbers.lean` evaluates the bound),
  `Soundness/` (forgeries under one hash function: a path, a WOTS+C signature and an opening of
  a few-time signature that reach a value of the key are the signer's, or their verification
  hashed a collision with a hash of the key; `Events.lean` names what a forgery can do, and
  `Scheme.lean` shows that a forgery breaks a hash of the key or has a new, covered digest),
  `Reduction/` (from the game of the model to the bound, for every few-time signature that a
  *shape* describes. The hashes of `N` keys as a graph over a hidden table:
  `Formats.lean` tells the formats of the hash inputs apart, `Layout.lean` turns a description
  of the tweakable hashes of one key into the graph of `N` keys, `Atoms.lean` describes
  payloads by their parts, `Hypertree.lean` describes the hypertree of a key, `Labelled.lean`
  evaluates the algorithms of a key under a hash function that follows the labels, `Keys.lean`
  reads the keys of `N` users off a table, `Game.lean` is the game of `N` keys with budgets and
  the secret keys behind two queries, `Translate.lean` answers these queries by revealing
  values of the table, `TableGame.lean` shows that under a table this is the game from its
  seeds, `Uniform.lean` replaces the hashes of the nodes by uniform labels and reduces the game
  to the simulator. Two users may have the same parameter: `Distinct.lean` bounds the tables in
  which two users share a seed, or share a parameter and a half of a label, `EncClash.lean`
  those in which an encoding of a user is the first valid encoding of another user with the
  same parameter, and `Count.lean` counts the hashes of a key.
  A won game: `Trace.lean`, `Public.lean`, `Reveals.lean`, `Breaks.lean`, `Event.lean`,
  `Invariant.lean` and `Won.lean` show that a won game of a table ends in an event: a hash call
  met a hidden target, an encoding collided with a signed one, or the digest of the forgery is
  new and covered.
  The lazy table: `LazyGame.lean`, `LazyHash.lean`, `LazyKeys.lean`, `LazyInvariant.lean`,
  `LazySign.lean` run the game with a table that is sampled when it is revealed;
  `LazyPotential.lean`, `EncPotential.lean` and `EncSearch.lean` bound the targets and the
  collisions with signed encodings by potentials.
  The covered digests: `Points.lean` (the points of the message digest; a *balanced* digest),
  `CoverPotential.lean`, `Land.lean`, `CoverGame.lean` (the potential: the cover game of the
  signatures to come, and what the randomizers of a signature can lose to digests that were
  asked for), `SignFrame.lean`, `Walk.lean`, `Grind.lean` (a signature does not raise the
  potential), `CoverBound.lean`, `LazyBound.lean` (the bound of the game of `N` keys; the keys
  that are revealed have the parameters of a uniform table).
  The game of the model: `Replay.lean`, `Runners.lean`, `BridgeSteps.lean`, `BridgePlay.lean`,
  `BridgeKeys.lean`, `Bridge.lean` couple the game of `Model/` with the game of the reduction,
  query by query (`advantage_le_bound`).
  The two few-time signatures: `ShapeLabels.lean`, `UniformBytes.lean`; `ForsShape.lean`,
  `ForsGuards.lean`, `ForsDigest.lean` and `ForestShape.lean`, `ForestLabels.lean`,
  `ForestGuards.lean`, `ForestDigest.lean` show that FORS and the forest are described and
  guarded by their shapes and that their digests are balanced; `Instances.lean` gives the
  bound for both).

Statement files do not import proof files, except `Statements/Theorems/`, whose theorems are
one-liners that delegate to the proof layer.

No `sorry`, no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
