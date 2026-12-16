import Rule30.ForwardLoomB75DiagonalEvidence
import Rule30.ForwardLoomB75DiagonalAlarm

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Hold the short record on either side of site 40.
The actual bit at that site is read, with no intervention. -/

open Rule30.TrackChime.Trio (State)
open Rule30.TrackChime.Beat (Kind)

def Shell (x : Row) (s : State) :=
  (∀j : Nat,span (encode s)≤j → j<33 → x j=false) ∧
  Has x 33 7 23 ∧ Has x 41 13202 2

variable {x y : Row} {s : State} {p : Policy} {h : Kind} {d m : Nat}

theorem keyBits (g : Ready x y (encode s)) (a : Shell x s) :
    Has x 0 13243 (record s (x 40)) := by
  have l : Has x 0 33 (code (encode s)) := by
    intro j u
    by_cases e : j<span (encode s)
    · exact g.word _ e
    rw [Int.zero_add,a.1 _ (by omega) u]
    exact (by decide +kernel : ∀q : State,∀i : Fin 33,span (encode q)≤i.val →
      (code (encode q)).testBit i.val=false) s ⟨j,u⟩ (by dsimp;omega)
  have pin : Has x 40 1 (x 40).toNat := by
    intro j u
    rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
    exact (by decide : ∀b : Bool,b.toNat.testBit 0=b) _
  have tail : Has x (40+↑(1:Nat)) 13202 2 := a.2.2
  have rest : Has x (33+↑(7:Nat)) 13203 (join 1 1 (x 40).toNat 2) := pin.append tail
  have top : Has x (0+↑(33:Nat)) 13210 (join 1 7 23 (join 1 1 (x 40).toNat 2)) :=
    a.2.1.append rest
  exact l.append top

theorem contact (g : Ready x (issue y) (encode s)) (a : Shell x s) (l : s≠3) :
    cue x s=x 40 := by
  rw [cue,read,atProbe g (keyBits g a)
    ((by decide +kernel : ∀q : State,offset (encode q)≤35) s),evidence _ _ l]

theorem pin (g : Ready x (issue y) (encode s)) (a : Shell x s) :
    sample x=activeBit s (x 40) := by
  by_cases l : s=3
  · subst s
    exact (latched g).1
  rw [forwards g l,contact g a l,activeBit,if_neg l]

theorem readPin (g : Ready x (slot p h y) (encode s)) (a : Shell x s) (l : s≠3) :
    Ready (run x 1048576) y (encode (p.next h s (x 40))) := by
  have e := step g
  rw [pin g a,activeBit,if_neg l] at e
  exact e

theorem enabled (g : Armed p x d) (m : Nat) (l : enable x m=true)
    (a : Shell (run x (1048576*m)) (reg p x d m)) :
    data x m=run x (1048576*m) 40 := by
  rw [(line g m).2,decide_eq_true_eq] at l
  rw [(line g m).1,activeBit,if_neg l]
  exact contact (loaded g m) a l

end Rule30.ForwardLoom.B75.Diagonal
