import Rule30.TrackSpoolSpindlePortalBranch

/-!
The generated control is a packet of fixed shape for each rank.
Only the interval from the low tap down to the site immediately
above the upper tap can participate. The same physical mask swaps
the two possible packets at every eligible visit of that rank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

def stencil (j : Nat) (z : Int) :=
  decide (q.tap (j+1)<z ∧ z≤q.tap j) && (q.stream 0 z ^^ q.stream (2^j) z)
def swap (j : Nat) (y : Row) : Row := fun z=> y z ^^ stencil j z

theorem used (j : Nat) : stencil j (q.tap j)=true := by
  have e := q.decreasing (show j<j+1 by omega)
  have u := q.active j 1
  rw [Nat.mul_one] at u
  rw [stencil,decide_eq_true (by omega),q.starts,u]
  rfl

theorem control (j : Nat) (y : Row) :
    lo j (swap j y)=(!lo j y) ∧ hi j (swap j y)=hi j y := by
  simp [lo,hi,swap,used,show stencil j (q.tap (j+1))=false by simp [stencil]]

theorem support (j : Nat) (y : Row) (z : Int)
    (e : z≤q.tap (j+1) ∨ q.tap j<z) : swap j y z=y z := by
  rw [swap,stencil,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]

theorem opposite (j m : Nat) (z : Int) (a : q.tap (j+1)<z) :
    (q.stream (2^j*m) z ^^ stencil j z)=q.stream (2^j*(m+1)) z := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_one]
    by_cases h : z≤q.tap j
    · rw [stencil,decide_eq_true ⟨a,h⟩,Bool.true_and,←Bool.xor_assoc,
        Bool.xor_self,Bool.false_xor]
    have u := q.periodic 0 j 1 z (by omega)
    rw [Nat.zero_add,Nat.mul_one] at u
    rw [stencil,decide_eq_false (by omega),Bool.false_and,Bool.xor_false,u]
  | succ m ih =>
    have u := q.periodic (2^j*m) (j+1) 1 z a
    rw [Nat.mul_one] at u
    rw [double,u,←ih,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

variable {x : Tape} {n i r s j m : Nat} {b : Bool}

theorem Loaded.packet (g : Loaded x n i b r) (l : visit s≤date i)
    (v : value r s=2^j*m) :
    ∀z,q.tap (j+1)<z → z<0 →
      swap j (atVisit x n s) z=q.stream (2^j*(m+1)) z := by
  intro z a c
  rw [swap,g.seen l _ c,v,opposite j m z a]

theorem Loaded.bit (g : Loaded x n i b r) (l : visit s≤date i)
    (v : value r s=2^j*m) (z : Int) (a : q.tap (j+1)<z) (c : z<0) :
    atVisit x n s z=if lo j (atVisit x n s) then q.stream (2^j) z else q.stream 0 z := by
  have u := (g.carry j m l v).2
  change lo j (atVisit x n s)=_ at u
  rw [u,g.seen l _ c,v]
  have p := q.periodic (2^j*(m%2)) (j+1) (m/2) z a
  rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div] at p
  rw [p]
  by_cases e : m%2=1
  · simp [e]
  simp [show m%2=0 by omega]


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
