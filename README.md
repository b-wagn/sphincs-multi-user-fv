# Multi-user security of SPHINCS-style signatures: Lean 4 formalization

**Note. Not human reviewed. No promises made. Use at your own risk.**

Strong unforgeability among `N` users, without corruption, for the leanSphincs constructions of
[sphincs.art](https://sphincs.art) in the random-oracle model. The aim is to compare the security
level among `N` users of its two few-time signatures: FORS and the two-level forest of WOTS keys.
Built on [VCVio](https://github.com/Verified-zkEVM/VCVio).

## The result

A scheme has `bits` bits of security among at most `N` users of whom each signs at most `r`
times (`HasSecurityBits`, `Model/BitSecurity.lean`) if, for every number of users up to `N`,
every adversary whose work is at most `q ≥ 1` wins with probability at most `q / 2^bits`. The
work is a number of calls to the random oracle: those of the adversary itself and those of the
verification of its forgery. Key generation, signing, computation and memory are not counted.

`Statements/Unforgeability.lean` proves the bits of leanSphincs with FORS (24 trees of height
10) and with the forest (8 trees). The key is one tree of height 24 under the code of 64 chains
of 4 positions: the full key, and the key pruned to `2^8` and to `2^12` instances. The numbers
of signatures per user are the limits that sphincs.art gives for one user, of each pair the
smaller with FORS and the larger with the forest. An entry is `FORS / forest`. The full key:

| users  | full, 293,000,000 | full, 336,700,000 |
|--------|-------------------|-------------------|
| 1      | 125 / 125         | 123 / 125         |
| `2^10` | 124 / 125         | 123 / 124         |
| `2^20` | 123 / 124         | 121 / 123         |
| `2^30` | 121 / 122         | 118 / 120         |
| `2^40` | 118 / 118         | 116 / 117         |

The pruned keys:

| users  | `2^8` kept, 7,099 | `2^8` kept, 8,154 | `2^12` kept, 101,900 | `2^12` kept, 116,600 |
|--------|-------------------|-------------------|----------------------|----------------------|
| 1      | 125 / 125         | 125 / 125         | 125 / 125            | 125 / 125            |
| `2^10` | 124 / 125         | 121 / 124         | 124 / 125            | 122 / 124            |
| `2^20` | 120 / 122         | 117 / 120         | 121 / 123            | 118 / 120            |
| `2^30` | 116 / 119         | 113 / 116         | 117 / 119            | 115 / 117            |
| `2^40` | 113 / 115         | 111 / 113         | 114 / 116            | 112 / 114            |

Every entry is a theorem and a lower bound on the bits. No attack is formalized: the tables
compare what is proved, not the true values.

How to read the tables:

* **Against a union bound.** A union bound over the users takes `log₂ N` bits from the bits of
  one user, 40 bits at `2^40` users (it is not formalized here). The entries at `2^40` users
  are 7 to 14 below those at one user.
* **The entries at one user are capped.** No entry exceeds 125: the bound has a term
  `6 / 2^128` per hash call that does not depend on the few-time signature, and at one user it
  is the larger term in every entry but FORS at 336,700,000 signatures. What depends on the
  few-time signature is the largest covered fraction (below). Its certified bounds fall by 8 to
  21 bits from one user to `2^40` users, and they separate FORS and the forest where the whole
  bits do not (`Proof/Parameters/Height24Fors.lean`, `Height24Forest.lean`).
* **Each few-time signature at its own limit.** At `2^40` users, FORS has 118, 113 and 114
  bits at its three limits, and the forest 117, 113 and 114 at its three. At an equal number of
  signatures the forest is ahead by 0 to 3 bits.
* **A term without an attack.** The last term of the bound (below) does not grow with the hash
  calls, and bits hold for every `q ≥ 1`, so it counts in full. It lowers two entries at `2^40`
  users by one bit: the forest on the full key at 293,000,000 signatures would have 119, and
  FORS on the key with `2^12` instances at 101,900 signatures would have 115. For a key of
  height `h` with one layer the term is a little above `N^2 · 2^(h - 224)`, so it allows fewer
  than `224 - h - 2 log₂ N` bits: at most 119 at `2^40` users and 99 at `2^50` users with
  these keys, whatever the few-time signature.

### Which scheme

`Scheme/LeanSphincs/` follows the Lean model of the FORS library of sphincs.art at version 3
(commit `8fdce4c`), for a wider range of parameters. With FORS it is meant to be that scheme,
hash call by hash call; the two were compared by reading, and no equivalence is proved.

Version 3 has no forest. The forest here is the few-time signature of version 2.1 under the
keys, the randomizers and the message digest of version 3. The forest scheme of version 2.1
itself differs around the few-time signature: it derives the parameter and the randomizer by
tweakable hashes, does not hash the root of the key into the message digest, and reads the
index after the selection. So the theorems with the forest are about the forest of sphincs.art
in the frame of its FORS scheme, which is what lets one proof cover both few-time signatures,
and not about a scheme that sphincs.art specifies.

The limits of sphincs.art are numbers of signatures at which it claims 127 bits for one user,
counting every hash call of its game, those of key generation and signing included. The bits
here count fewer calls as work, so 125 here and 127 there are not the same measure.

### The bound behind the bits

For every valid shape of the key, with FORS or with the forest (of at least two trees), an
adversary among `N` users that asks every user for at most `r` signatures and makes at most
`qH` hash calls (its own and those of the verification of its forgery) wins with probability
at most

```
qH · (coverMax + 6 / 2^128 + 2 N / 2^256) + N (N - 1) / 2 · (2 hashes + 2 + 4 qH) / 2^256
```

(`forgeryBound`; `Fors.advantage_le_forgeryBound` and `Forest.advantage_le_forgeryBound` in
`Proof/Reduction/Instances.lean`). `coverMax` is the expected largest fraction of digests that
the `r` signatures of one of the `N` keys cover (`Proof/Cover/Covered.lean`); it carries the
dependence on the few-time signature, on the pruning and on the number of signatures.
Certified upper bounds on it are in `Proof/Parameters/Height24Fors.lean` and
`Height24Forest.lean`. `hashes` is a bound on the number of hashes of a key (`Params.hashes`,
`Proof/Reduction/Count.lean`): about `2^(h + 32)` for a key of height `h` with one layer, and
below `2^(h + 35)` for every valid key with FORS or the forest. It depends on the size of the
few-time signature too, but little.

Two users may have the same 128-bit parameter; the last term is what this costs. With
probability `N (N - 1) / 2 / 2^128` two users do, and then a hash call can meet a hash of both
(`4 qH / 2^128`), or the two keys could agree in one of their hashes
(`(2 hashes + 2) / 2^128`). The second part does not depend on the adversary: the proof
replaces the hashes of the keys by independent labels, which asks that two users with the same
parameter hash different inputs everywhere. It counts every hash of a key, most of them the
`2^32` encodings of every WOTS+C key, whether or not a signer computes them. At `2^40` users
with keys of height 24 it is about `2^-120`. No attack stands behind it.

### Completeness

The scheme fails if some signing request is answered by `⊥` or by a signature that does not
verify (`HasCompletenessError`, `Model/Completeness.lean`). `Statements/Completeness.lean`
proves that this happens with probability at most `2^-245000` for a key that keeps every index
and at most `2^-64000` when at most 16 levels are pruned: with FORS of any size or the forest
of at most 64 trees, under the two codes of sphincs.art (version 3; version 2.1 has the first
only), for every number of users and every adversary, whatever the bounds on its requests and
its hash calls. The error comes from `⊥` alone: a signature that the signer returns verifies,
under every hash function. The bound behind the numbers (`completenessError`,
`Proof/Completeness/Error.lean`) counts every walk of randomizers that a signer could take, so
it says nothing for a key with 23 or more pruned levels.

### What the theorems do not say

* **No lower bound.** Nothing here shows that an entry cannot be improved, and no attack is
  formalized.
* **The work includes the verification.** Verifying a forgery takes a few hundred hash calls
  with these keys, so `q` is never small. For an adversary that makes `q'` hash calls itself
  the theorems give `(q' + V) / 2^bits`, with `V` the calls of the verification, which no
  theorem here bounds.
* **Classical random-oracle model.** One oracle on byte strings stands for every use of the
  hash function. There is no statement for quantum adversaries.
* **Messages of 32 bytes.** Hashing a longer message first is outside the theorems. Signatures
  are structured values; their encoding as bytes is not modelled.

## Other parameters

The proofs do not depend on the sizes. The reduction holds for every valid shape of the key
(`Params.Valid`: height up to 32, any number of layers, any pruning inside the top layer, any
WOTS+C code whose digits cover 128 bits), for FORS with any `k` trees of height `a` with
`k · 2^a ≤ 2^32`, and for the forest with 2 to 8 trees. What the scheme itself fixes is fixed
here too: nodes of 128 bits, counters of 32 bits, and the inner sizes of the forest.

A parameter set is specific only in its numbers, and these are checked by the kernel by
evaluation. Adding one takes no new proof:

1. **The key.** A value `p : Params`; `p.Valid` holds by `decide`.
2. **The table of the few-time signature**, if its sizes are new. Two declarations, as in
   `Proof/Parameters/Fors24x10.lean`: the compiler writes the table of moments and the kernel
   checks that it lies above the moments.
3. **A certificate** for the largest covered fraction, for the heights `h` and `b` of the key,
   `2^ν` users and `r` signatures per user. `Search.certificate` (`Proof/Cover/Search.lean`)
   finds it and prints it as a theorem to paste:
   ```lean
   #eval Search.certificate "kept12_101900_users40" "table_24_10" table_24_10
     (h := 24) (b := 12) (ν := 40) (r := 101900)
   ```
4. **The bits.** `#eval bitsOf ν (p.hashes nodes) q` gives the bits that the value `q` of the
   certificate reaches (`nodes` is `3 * (k * 2 ^ a) + 1` for FORS and `59120` for the forest).
   The theorem is one line, as every theorem of `Statements/Unforgeability.lean`:
   ```lean
   theorem fors_kept12_101900_users40 :
       HasSecurityBits (scheme (Params.pruned 24 12) (fors 24 10)) adversaryWork
         (2 ^ 40) 101900 114 :=
     Fors.hasSecurityBits_of_certificate (by decide) (by decide) Cover.Fors.table_24_10_above
       Cover.Fors.Height24.kept12_101900_users40 (by decide +kernel)
   ```

The key pruned to `2^12` instances was added this way. A search takes under half a minute and
the kernel checks a certificate in about 20 seconds. A table has a row for every number of
signatures at one instance up to 170. A certificate reads the rows up to a last one, `L`, and
counts an instance with more signatures as covered entirely: it needs `r < (L + 2) · 2^b`, and
it is good only if the signatures per kept instance, `r / 2^b`, are well below `L` (here they
are 17 to 32, with `L` 140 or 170). A table of FORS can be given more rows; the moments of the
forest are evaluated up to 170.

The numbers of `Statements/Completeness.lean` are for the two codes of sphincs.art. Another
code needs the number of its codewords, one evaluation as in
`Proof/Completeness/Codewords.lean`.

## Build

```
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.34.0`, VCVio pinned in `lakefile.toml`. The tables and
certificates of `Proof/Parameters/` are checked by the kernel (`decide +kernel`): about 13
minutes when the two files of certificates build side by side, each with about 4.5 GB of
memory. The rest of the library builds in a few minutes.

## Layout

* `Sphincs/Model/` — the security notions:
  `SignatureScheme.lean` (key generation, signing, verification),
  `RandomOracleModel.lean` (one shared hash oracle, cost per call),
  `MultiUserUnforgeability.lean` (MU-SUF-CMA: `N` users, no corruption),
  `BitSecurity.lean` (bits of security among `N` users),
  `Completeness.lean` (the scheme fails if a signing request is answered by `⊥` or by a
  signature that does not verify; the two are reported separately).
* `Sphincs/Scheme/LeanSphincs/` — the construction:
  `Parameters.lean`, `Types.lean`, `Hashing.lean` (the input formats of the one hash function),
  `WotsC.lean`, `Merkle.lean` (the trees of the hypertree, pruning),
  `FewTime.lean` with its two instances `Fors.lean` and `Forest.lean`,
  `Scheme.lean` (the signature scheme).
* `Sphincs/Statements/` — the theorems (`Proof/Axioms.lean` prints the axioms of every one):
  `Unforgeability.lean` (the bits of security among `N` users, with FORS and with the forest),
  `Completeness.lean` (a signing request fails with negligible probability; a signature that
  the signer returns verifies under every hash function).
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
  `Cover/` (`Covered.lean` defines the covered digests and `coverMax`, the expected largest
  covered fraction among `N` users; then the cover game, the bound on `coverMax` from the
  moments of the levels of an instance, and the moments of both few-time signatures:
  `ForsMoments.lean` for FORS; `Compose.lean`, `Packed.lean`, `Grid.lean` and `Forest*.lean`
  for the forest, whose moments are composed from those of one WOTS key. `Certificate.lean`
  turns a table of moments and an evaluation of the bound into a bound on `coverMax`,
  `Search.lean` finds the evaluation, and `Users.lean` shows that fewer users cover less),
  `Parameters/` (everything that is specific to a parameter set, all of it checked by
  evaluation: `Fors24x10.lean` and `Forest8.lean` hold the tables of moments of the two
  few-time signatures, `Height24Fors.lean` and `Height24Forest.lean` the certificates for the
  keys of height 24, with the certified bounds on `coverMax` side by side),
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
  `Error.lean` defines the bound `completenessError`, `Codewords.lean` counts the codewords of
  WOTS+C, `Numbers.lean` evaluates the bound and `Schemes.lean` states it for FORS and for the
  forest),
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
  guarded by their shapes and that their digests are balanced; `ForgeryBound.lean` defines
  the bound, `Instances.lean` proves it for both, and `Bits.lean` turns it into bits of
  security, from a bound on `coverMax` or from a certificate).

The theorems of `Statements/` are one-liners that delegate to the proof layer. `Model/` and
`Scheme/` do not import proof files.

No `sorry`, no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
