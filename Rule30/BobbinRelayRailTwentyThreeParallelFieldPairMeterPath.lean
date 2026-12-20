import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeter

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Each list of primitive words gives a certified physical transition. The number of pulse periods depends on the two incoming data bits.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Meter

def instruction : List Part → List Bool
  | [] => []
  | a::t => a.word ++ instruction t

def rays : List Part → Nat
  | [] => 0
  | a::t => a.rays+rays t

def shift : List Part → Table
  | [],p => p
  | a::t,p => shift t (a.move p)

def pulses : List Part → Bits → Nat
  | [],_ => 0
  | a::t,p => a.gain p+pulses t (a.move p)

theorem footprint (v : List Part) : width (instruction v)=rays v := by
  have ext (u z : List Bool) : width (u++z)=width u+width z := by
    induction u with
    | nil => simp [width]
    | cons b u ih => simp [width,ih,Nat.add_assoc]
  induction v with
  | nil => rfl
  | cons a t ih => rw [instruction,ext,ih,a.shape,rays]

theorem certified (v : List Part) (p : Bits) :
    Works (label p) (label (shift v p)) (instruction v) (pulses v p) := by
  induction v generalizing p with
  | nil =>
    intro x s n _ h d _
    exact ⟨⟨h,d⟩,rfl⟩
  | cons a t ih =>
    intro x s n
    exact Works.follow (a.correct p) (ih (a.move p))

def readPart : Nat → Part
  | 1 => .u0
  | 2 => .u1
  | 3 => .u2
  | 4 => .u3
  | 5 => .u4
  | 6 => .u5
  | 7 => .u6
  | 8 => .u7
  | 9 => .u8
  | 10 => .four
  | _ => .eight

def expand : Nat → Nat → List Part
  | 0,_ => []
  | n+1,v => if v=0 then [] else readPart (v%16)::expand n (v/16)

def words : Array Nat := #[
  0x1163111bbbbbbbbbbbb, 0x99115411abbbbbb, 0x993111a3b21abbbb, 0x9911515abbbbbb,
  0x9961131bbbbbbb, 0x99991154ab, 0x116915151112111abbbb, 0x99991515111b,
  0x999116511421, 0x9911551abbbbbb, 0x91165115112bbbbb, 0x99995112111211,
  0x96115a512111abbbb, 0x99995115111b, 0x99996113111ab, 0x11691311a3b21112111abb,
  0x9999311a6111b, 0x9996111611611b, 0x91165a512111abbbb, 0x99995111511b,
  0x999611151421, 0x99115141911b9, 0x99991611311ab, 0x9996a61161b,
  0x16199975ab, 0x999611161811b, 0x9911611616126, 0x991152111a2bbbbb,
  0x96115117abbbbbb, 0x9999712bb, 0x96111511152bbbbb, 0x99991514ab,
  0x99993b2113, 0x1161169116111bbbbbb, 0x99911693111ab, 0x9991161163a2,
  0x96115a52bbbbb, 0x99995114ab, 0x9999311a811b, 0x99991511151b,
  0x99991163111ab, 0x9996a63a2, 0x116915129941, 0x9996116116111b,
  0x99931133331, 0x99115511991b, 0x99961115152, 0x9996113a821,
  0x99611912551, 0x9996116a61b, 0x996a661162, 0x161996112517,
  0x996a616126, 0x996633331, 0x96115a2111a21112bbb, 0x999941a21112,
  0x99991161311ab, 0x91159211991112, 0x999116115412, 0x999161161811b,
  0x116915192194, 0x9991166113a2, 0x996116a643, 0x911592a9219,
  0x9996a5412, 0x999611611811b, 0x96111519952, 0x9996116113a2,
  0x996a611643, 0x1169116116911a9111, 0x996116a662, 0x996363331,
  0x96115119952, 0x99611151753, 0x99611811653, 0x96115119782,
  0x996a611662, 0x96a6611763, 0x1169116912166, 0x96a67883,
  0x611788666, 0x91154111bbbbbbbbb, 0x11651151121abbbbbbb, 0x91159151911abbb,
  0x93111a3b211bbbbbbb, 0x9995112111a2111bb, 0x961151195112111bb, 0x991154119111abbb,
  0x996111517111abbb, 0x91161165111514111ab, 0x61151171bbbbbbbbb, 0x99951141bbbb,
  0x961115195112111bb, 0x9997121abbbb, 0x9993111a311a211bb, 0x96a65111514111ab,
  0x991611511151211bb, 0x996a61311a211bb, 0x911611611613b2111211, 0x115911abbb941191,
  0x116911592111a2111a21, 0x11691161511152111a21, 0x1169115511211a91ab, 0x1169116151711121bb,
  0x1169116116311a2111a21, 0x1619611151115511ab, 0x116911611616a2bb, 0x11611693111a31a311a3,
  0x9611311abbbbbbbbb, 0x9995115bbbb, 0x99916113111bbbb, 0x99911541bbbb,
  0x9996113abbbb, 0x996a611611abbb, 0x996115117111abbb, 0x996a6311a2111bb,
  0x91161161611612111bb, 0x99915141bbbb, 0x9991163abbbb, 0x996116a611abbb,
  0x9993111a3b2bb, 0x99611611311a2111bb, 0x96a61611612111bb, 0x991161161311a211bb,
  0x96111611611311a411ab, 0x9311a611311a61131a31, 0x991611151412abb, 0x996116113b21bb,
  0x96a61166a21bb, 0x991611611311a211bb, 0x96a61161311a411ab, 0x1161166116116114111ab,
  0x99131a3111a311a31a3, 0x96a63111a31a311a3, 0x1611611616113111a31a3, 0x9991515bbbb,
  0x999311a6bbbb, 0x996111611311a211bb, 0x991165115112111bb, 0x9961116116111abbb,
  0x91611611611611211bb, 0x99116116311a2111bb, 0x91166111611612111bb, 0x91161163111a311a31a3,
  0x9911693abbbb, 0x996116116bbbb, 0x96116111611611211bb, 0x99161161311a2111bb,
  0x991311a311a311a31a3, 0x96a63111a311a31a3, 0x96116116111311a411ab, 0x96111611311a311a31a3,
  0x1611611611611311a31a3, 0x991611613b21bb, 0x96116a66a21bb, 0x6a6611611611511ab,
  0x96116a61311a411ab, 0x9611311a6111311a31a3, 0x1161161611611311a31a3, 0x96116113111a31a311a3,
  0x6116111616113111a31a3, 0x311a6113333333]

def recipe (i : Nat) := expand 22 words[i]!

def checksum (i : Nat) (p : Bits) := 100+i/(3^digit p)%3

theorem checked : ∀i : Fin 162, rays (recipe i.val)=1854 ∧
    ∀b h : Bool, shift (recipe i.val) (b,h)=spin (decide (81≤i.val)) (b,h) ∧
      pulses (recipe i.val) (b,h)=checksum i.val (b,h) := by
  decide +kernel

end Meter

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
