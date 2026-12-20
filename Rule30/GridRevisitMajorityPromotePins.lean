import Rule30.GridRevisitMajorityPromoteRow

/-!
The adder operand occupies one initial site. It is disjoint from every signed instruction, including on programs that would underflow.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Promote
open Ripple (history)
variable {q : Bool} {z : Nat}

open Script (center blank)
variable {p : List Op} {u : Input}

def fresh (m : Nat) : Int := -215-168*↑m

theorem outside (p : List Op) (u : Input) (a : Bool) (i : Int)
    (l : i< -223-168*↑p.length ∨ ↑(center p.length)<i) : row p u a i=false := by
  rw [row,HiddenTile.Fir.view,RingScan.row]
  split
  · rfl
  unfold center at *
  rw [image,Rec.concat,if_neg (by unfold socket;omega),Rec.concat,
    if_neg (by unfold socket; omega)]
  rfl

theorem operand (p : List Op) (u : Input) (a : Bool) : row p u a (fresh p.length)=a := by
  rw [row,HiddenTile.Fir.view,RingScan.row,if_neg (by unfold fresh center; omega),
    image,Rec.concat,if_neg (by unfold fresh center socket; omega),Rec.concat]
  have c : (-(-↑(center p.length) + fresh p.length)).toNat - socket p.length =6 := by
    unfold fresh center socket
    omega
  rw [c,if_pos (by decide)]
  cases a <;> decide

theorem separate (p : List Op) (j : Fin p.length) : fresh p.length<Script.pin p j := by
  have f := p[j.val].fits
  have g := j.isLt
  unfold fresh Script.pin center
  omega

theorem wired (p : List Op) (u : Input) (a : Bool) (j : Fin p.length) :
    row p u a (Script.pin p j)=u j := by
  have g := Script.locate p j
  unfold Script.date at g
  rw [row,HiddenTile.Fir.view,RingScan.row,if_neg (by omega),image,Rec.concat,
    if_pos (by unfold center socket;omega), source,
    Script.map p u u (load false blank) Logic.boot (by decide),
    (Script.unique p _ _ j.isLt).mpr (by unfold Script.pin;omega)]

theorem common (p : List Op) (u v : Input) (a b : Bool) (i : Int)
    (h : ∀j,i≠Script.pin p j) (f : i≠fresh p.length) : row p u a i=row p v b i := by
  by_cases l : i< -223-168*↑p.length ∨ ↑(center p.length)<i
  · rw [outside _ _ _ _ l,outside _ _ _ _ l]
  rw [row,row,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row,
      if_neg (by omega),if_neg (by omega),image,image]
  simp only [Rec.concat]
  split
  · rw [source,source,Script.map p u v (load false blank) Logic.boot (by decide)]
    split
    · rename_i j e
      have x := Script.range p _ _ e
      have y := (Script.unique p _ _ x).mp e
      exact False.elim (h ⟨j,x⟩ (by unfold Script.pin; simp only;omega))
    rfl
  split
  · have e : ∀a b : Bool,∀j : Fin 15,j.val≠6→(face a).testBit j.val=(face b).testBit j.val := by
      decide +kernel
    rename_i k
    apply e a b ⟨_,k⟩
    simp only
    unfold fresh socket center at *
    omega
  rfl

end Promote
end Signed

end Rule30.Grid.Revisit.Majority
