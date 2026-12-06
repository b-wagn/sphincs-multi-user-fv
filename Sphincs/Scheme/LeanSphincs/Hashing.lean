import Sphincs.Scheme.LeanSphincs.Types
import Sphincs.Model.RandomOracleModel

/-!
# leanSphincs: hashing

One hash function `H` with 32-byte outputs (Keccak-256), modelled as one random oracle on byte
strings. Its inputs have four formats:

* `P ‖ ADRS ‖ payload`: the tweakable hashes and the secret derivations, with FIPS 205's 32-byte
  address `ADRS`;
* `tag ‖ S ‖ i`: the derivations of `P` and `SK.prf` from the seed;
* `SK.prf ‖ P ‖ M'`: the randomizer of a message;
* `P ‖ root ‖ m ‖ BE32(i) ‖ R`: the calls of the message digest.
-/

open OracleComp OracleSpec

namespace Sphincs.LeanSphincs

abbrev HashSpec := RandomOracleModel.HashSpec Bytes HashOutput
abbrev OracleWorld := RandomOracleModel.World Bytes HashOutput

/-! ## Addresses (FIPS 205 §4.2, 32-byte form) -/

inductive AddressType where
  | wotsHash | wotsPk | tree | forsTree | forsRoots | wotsPrf | forsPrf | wotsEncoding | surrogate
  | forestPrf | forestChain | forestLeaf | forestSubtree | forestSuperChild | forestTree
deriving DecidableEq

/-- Types 0 to 6 are FIPS 205's; 7 is the WOTS+C encoding, 11 the surrogate, and 12 to 17 the
forest's. -/
def AddressType.code : AddressType → ℕ
  | .wotsHash => 0
  | .wotsPk => 1
  | .tree => 2
  | .forsTree => 3
  | .forsRoots => 4
  | .wotsPrf => 5
  | .forsPrf => 6
  | .wotsEncoding => 7
  | .surrogate => 11
  | .forestPrf => 12
  | .forestChain => 13
  | .forestLeaf => 14
  | .forestSubtree => 15
  | .forestSuperChild => 16
  | .forestTree => 17

/-- The layer (counted from the bottom), the tree, the type, the key pair, a chain or a height,
and a chain step or a node number. -/
structure Address where
  layer : ℕ := 0
  tree : ℕ := 0
  kind : AddressType
  keyPair : ℕ := 0
  chainOrHeight : ℕ := 0
  hashOrIndex : ℕ := 0
deriving DecidableEq

/-- The tree on 12 bytes and every other field on 4, most significant byte first. -/
def Address.toBytes (address : Address) : Bytes :=
  bytesBE 4 address.layer ++ bytesBE 12 address.tree ++ bytesBE 4 address.kind.code ++
    bytesBE 4 address.keyPair ++ bytesBE 4 address.chainOrHeight ++ bytesBE 4 address.hashOrIndex

namespace Hashing

/-! ## Inputs -/

/-- The 11 ASCII bytes of `leanSPHINCS`. -/
def tag : Bytes := [108, 101, 97, 110, 83, 80, 72, 73, 78, 67, 83]

/-- `P ‖ ADRS ‖ payload`. -/
def tweakableInput (parameter : Digest) (address : Address) (payload : Bytes) : Bytes :=
  bytes 16 parameter ++ address.toBytes ++ payload

/-- `tag ‖ S ‖ i`. -/
def seedInput (seed : Seed) (domain : UInt8) : Bytes :=
  tag ++ bytes 32 seed ++ [domain]

/-- `M' = 0 ‖ |tag| ‖ tag ‖ m`: pure SLH-DSA's framing of the message, with the tag as context. -/
def framedMessage (message : Message) : Bytes :=
  [0, 11] ++ tag ++ bytes 32 message

/-- `SK.prf ‖ P ‖ M'`: FIPS 205's `PRF_msg` with `opt_rand = P`. -/
def randomizerInput (prf : HashOutput) (parameter : Digest) (message : Message) : Bytes :=
  bytes 32 prf ++ bytes 16 parameter ++ framedMessage message

/-- `P ‖ root ‖ m ‖ BE32(i) ‖ R`: FIPS 205's `H_msg` in counter mode, the randomizer last. -/
def digestInput (pk : PublicKey) (message : Message) (call : ℕ) (randomizer : Digest) : Bytes :=
  bytes 16 pk.parameter ++ bytes 16 pk.root ++ bytes 32 message ++ bytesBE 4 call ++
    bytes 16 randomizer

/-! ## Calls -/

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

def hash (input : Bytes) : m HashOutput := query (spec := HashSpec) input

/-- `Th(P, ADRS, M)`: FIPS 205's `F`, `H` and `T_l`, 16 bytes. -/
def tweakable (parameter : Digest) (address : Address) (payload : Bytes) : m Digest := do
  return firstHalf (← hash (tweakableInput parameter address payload))

/-- `PRF(P, S, ADRS)`, all 32 bytes: one derivation gives two secrets. -/
def derive (parameter : Digest) (seed : Seed) (address : Address) : m HashOutput :=
  hash (tweakableInput parameter address (bytes 32 seed))

end Hashing

end Sphincs.LeanSphincs
