import Rule30.ForwardDelayLane
import Rule30.ForwardSliceProbe

/-!
Two successive searches, timed by the same unit U. The entrance
and exit lags are implicit in the physical position of the sensor.
Both sample times are relative to the start of the visit.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open ForwardSlice (combine)

def opening (U : Nat) := 2*(U*U)+U
def middle (U : Nat) := 18*(U*U)+3*U
def finish (U : Nat) := 82*(U*U)+3*U

def visit (U : Nat) (x : Row) := slots (2*U) ⟨x,none⟩ (4*U)

structure Reading where
  scene : Row
  value : Option Bool

def read (U : Nat) (x : Row) : Reading :=
  let a := visit U x
  let b := visit (2*U) (frame a.scene (2*U))
  ⟨b.scene,combine (a.held.getD false) (b.held.getD false)⟩

variable {x : Row} {U : Nat} {r s i : Int}

theorem first (g : Rightmost (frame x (2*U)) x r)
    (v : 4∣U) (a : r≤i) (b : i-r<↑(4*U:Nat)) :
    visit U (view x (opening U) i)=
      ⟨view x (opening U+16*(U*U)) (r-1),some (frame x U r)⟩ := by
  have e : 2*(2*U)*(4*U)=16*(U*U) := by
    rw [←Nat.mul_assoc 2 2,Nat.mul_mul_mul_comm]
  have z : frame x (opening U) r=frame x U r := by
    obtain ⟨m,u⟩ := v
    have q : U*U=4*(U*m) := by rw [Nat.mul_left_comm,←u]
    rw [show opening U=U+2*(2*U)*(2*m) by
      rw [opening,←Nat.mul_assoc 2 2,Nat.mul_mul_mul_comm,q]
      omega]
    exact repeated g _ _
  rw [visit,survey g _ _ _ a b,e,z]

theorem second (g : Rightmost (frame x (4*U)) x s)
    (v : 4∣U) (a : s≤i) (b : i-s<↑(8*U:Nat)) :
    visit (2*U) (view x (middle U) i)=
      ⟨view x (finish U) (s-1),some (frame x (3*U) s)⟩ := by
  have e : middle U+2*(4*U)*(8*U)=finish U := by
    rw [middle,finish,←Nat.mul_assoc 2 4,Nat.mul_mul_mul_comm];omega
  have z : frame x (middle U) s=frame x (3*U) s := by
    obtain ⟨m,u⟩ := v
    have q : U*U=4*(U*m) := by rw [Nat.mul_left_comm,←u]
    rw [show middle U=3*U+2*(4*U)*(9*m) by
      rw [middle,←Nat.mul_assoc 2 4,Nat.mul_mul_mul_comm,q]
      omega]
    exact repeated g _ _
  rw [visit,show 2*(2*U)=4*U by omega,show 4*(2*U)=8*U by omega,survey g _ _ _ a b,e,z]

theorem both (g : Rightmost (frame x (2*U)) x r) (h : Rightmost (frame x (4*U)) x s)
    (v : 4∣U) (a : r≤i) (b : i-r<↑(4*U:Nat))
    (d : s<r) (e : r-1-s<↑(8*U:Nat)) :
    read U (view x (opening U) i)=
      ⟨view x (finish U) (s-1),combine (frame x U r) (frame x (3*U) s)⟩ := by
  rw [read,first g v a b]
  dsimp only
  rw [along,show opening U+16*(U*U)+2*U=middle U by unfold opening middle;omega,
    second h v (by omega) e]
  rfl

end Rule30.ForwardDelay
