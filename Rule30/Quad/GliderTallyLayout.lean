import Rule30.Quad.GliderTableTile
import Rule30.Quad.GliderTableEdit

/-!
A stack of waiting records. One passage takes 1,932 ticks plus
or minus a multiple of 23. An odd multiple complements the two
copies of the control bit on every still waiting record.

Each record has 2,524 rays. Its next control is the NOR of the
loaded pair for a probe, zero for gain and one for spend.
-/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet Plan.Packed Table

inductive Card where
  | probe (a b : Bool)
  | gain
  | spend

def answer (a b : Bool) := !(a || b)

def value : Card → Bool
  | .probe a b => answer a b
  | .gain => false
  | .spend => true

def span (q : Bool) := if q then 33 else 38

def head (q : Bool) := if q then 0x1973f1dd4 else 0x3636ca37c8

def duration (c : Card) (q : Bool) :=
  match c with
  | .probe a b => 1932-23*q.toNat+23*(answer a b).toNat
  | .gain => 1932+23*q.toNat
  | .spend => 1909+23*q.toNat

def raw : Card → Nat
  | .probe false false =>
    0xf5572a815778775f9da43b7a5e0ba4b83d473fe7f9ac34bcc75b0acbad69d40bee64758ca670ea9df5840d7dc3d5638bd020853be91ac0c77ffd589c5fa3fb2dae7f1c262da1c57d825b67acdffe888ca5a38a2abe43c9d8d7e61435fe35df287bed319c4a7f7c4cb218cbf666901cccaec0ad9648b555baceabef156348f1eb89a19284630398e321a66702e3ce5f1353bade8af5758c5edb51d2862d80d1bde1e4bf05c6b8489c4646871ec0539137f3100110f47e701890d54c86f291582cf6b2520e187c16930b1dfce16a601a2d0ee8d544611a913d5792b865ecb64c15a84323f818c6a8cfde6ebeac9a260dcfbd01db803b91683982df9554eabea219d59412f34a7e939fbe89e7d09365a11df3c58576236ab1fa6d75c428cbe0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a
  | .probe false true =>
    0xf5572a815778775f9da43b7a5e0ba4b83d473fe7f9ac34bcc75b0acbad69d40bee64758ca670ea9df5840d7dc3d5638bd020853be91ac0c77ffd589c5fa3fb2dae7f1c262da1c57d825b67acdffe888ca5a38a2abe43c9d8d7e61435fe353aafd532f3349cc77989b4be9b69f9573927242a0569608c5ea19a31cd7e910b73416b0811acc8c0fe32204d504195fbef5991dc60173249541cf49b92862a725cfb062bcf522fb4509a14926eee1b479ebaa90f96cc15270378c9054c86f291582cf6b2520e187c16930b1dfce16a601a2d0ee8d544611a913d57928857d181fdc616e012787bf635f7c34991342dccf0033876d57ce56c43af0cf19554eabea219d59412f34a7e939fbe89e7d09365a11df3c58576236ab1fa6d75c428cbe0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a
  | .probe true false =>
    0xf5572a815778775f9da43b7a5e0ba4b83d473fe7f9ac34bcc75b0acbad69d40bee64758ca670ea9df5840d7dc3d5638bd020853be91ac0c77ffd589c5fa3fb2dae7f1c262da1c57d825b67acdffe888ca5a38a2abe43c9d8d7e61435fe353aafd532f3349cc77989b4be9b69f9573927242a0569608c5ea19a31cd7e910a32f8c22b3ba405686a23ba9a504a8a2eeefd72d0d63513bc1802a2c9765e646831ea85ce31999def55ed69fc9354637cf49773bb4029882cf1d0fd419daa46ef08d0df6963ac9b672647b2c8fb62d1f73213d034c1e2aa091c54d3deb865ecb6b9fc7098b68715f6096d9eb37ffa2232968e28aaf90f27635f9850d7f8d4eabf54cbccd2731de626d2fa6da7e55ce49c90a815a582317a8668c735fa4428cbe0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a
  | .probe true true =>
    0xf5572a815778775f9da43b7a5e0ba4b83d473fe7f9ac34bcc75b0acbad69d40bee64758ca670ea9df5840d7dc3d5638bd020853be91ac0c77ffd589c5fa3fb2dae7f1c262da1c57d825b67acdffe888ca5a38a2abe43c9d8d7e61435fe353aafd532f3349cc77989b4be9b69f9573927242a0569608c5ea19a31cd7e910a32f8c22b3ba405686a23ba9a504a8a2eeefd72d0d63513bc1802a2c9765e646812ecd11bf81c179a25900e91e6017ddb391e2ffd4dc85882a99fcb8a61aad1564092ba85002e5aa6e9b9dd5852e89f76068a1a57fcaf3837e09e804b0eb02cbc6ac5a2acc735aeee42154252e07fd56b50717f11c89606edc671a590562e4aa5b5dea4780499e06200765e5260a912f1d87b1f442cbff081146a421a2ef34be0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a
  | .gain =>
    0xc7aa1738c66677bd57b5a7f24d518df3d25dceed00a620b3c743f50676ab454d5f468a37acbfb3ad613b4d7caeee618d1cf06f572290b6854535b0925697b2d93056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e555df287bed319c4a7f7c4cb218cbf666901cccaec0ad9648b555baceabef1543fb6a6bd7fe9d1ac471088d0369bb222fc7af1d493a967e24072bfda04601862d80d1bde1e4bf05c6b8489c4646871ec0539137f3100110f47e701890d559aad1564091d63299c3aa77d61035f70f558e2f408214efa46b031dfff562717e8fecbc6ac5a2acc735aeee42154252e07fd56b50717f11c89606edc671a590562e4aa5b5dea4780499e06200765e5260a912f1d87b1f442cbff081146a421a2ef34be0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a
  | .spend =>
    0xc7aa1738c66677bd57b5a7f24d518df3d25dceed00a620b3c743f50676ab454d5f468a37acbfb3ad613b4d7caeee618d1cf06f572290b6854535b0925697b2d93056a10c8fe0631aa33f79bafab26898373ef4076e00ee45a0e60b7e555df287bed319c4a7f7c4cb218cbf666901cccaec0ad9648b555baceabef156348f1eb89a19284630398e321a66702e3ce5f1353bade8af5758c5edb51d2865c6bd5441ec8825dae6fb8106f79f2d7813baf82777a261a4f3fd95548a72a821b564092ba85002e5aa6e9b9dd5852e89f76068a1a57fcaf3837e09e804b0eb02cb64c15a84323f818c6a8cfde6ebeac9a260dcfbd01db803b91683982df9554eabea219d59412f34a7e939fbe89e7d09365a11df3c58576236ab1fa6d75c428cbe0c972ec32d15b26cb84a22ca7cb909d7fc59983b3f249996a76724044f1a

def tile (c : Card) (r : Nat) :=
  evolve (join 1 2524 (raw c) (raw (.probe false false))) (r%46)

def phase (q : Bool) := 23*q.toNat
def clock (r : Nat) := line (44+r)
def waiting (c : Card) (q : Bool) := tile c (phase q)
def Mark (x : Row) (j : Int) (q : Bool) := Has x j (span q) (head q)
def Stored (x : Row) (j : Int) (c : Card) (q : Bool) := Has x j 2524 (waiting c q)

def entry (c : Card) (q : Bool) : Cut :=
  ⟨44,2524+span q,join 1 2524 (waiting c q) (head q)⟩

def exitAt (q : Bool) (t : Nat) : Cut := ⟨44+t,span q,head q⟩

def spot (c : Card) (t n : Nat) : Cut :=
  ⟨44+t,n,evolve (entry c false).raw t⟩

/-- An intervention used to test a previously written control bit. -/
def alter (c : Card) (q : Bool) (i : Nat) : Cut :=
  ⟨44,2524+span q,(entry c q).raw ^^^ (1 <<< i)⟩

/-- Flip the zero-test site two ticks after an idle launch. -/
def early (c : Card) := tile c 2 ^^^ (1 <<< 2521)

def forced (c : Card) : Cut :=
  ⟨90,2524,evolve (early c) 44⟩

def putPair (x : Nat) (a b : Bool) :=
  (x ^^^ (((x >>> 1144) &&& 3) <<< 1144)) ^^^ ((2*a.toNat+b.toNat) <<< 1144)

def resetAt (c : Card) (n : Nat) (a b : Bool) : Cut :=
  ⟨1079,n,putPair (spot c 1035 n).raw a b⟩

def resultAt (c : Card) (n : Nat) (a b : Bool) : Cut :=
  ⟨1146,1113,evolve (resetAt c n a b).raw 67⟩

end Rule30.Quad.Glider.Tally
