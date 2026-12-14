import Rule30.QuickLibraryCourierKeys

/-!
Read the command at the receiver. One address directs the transmitted
bit to ray r. The other directs it one ray farther, with r itself as
the gate. The effect of changing just the transmitted bit has no
earlier effect on *any* ray at or below the receiver.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def Issued (x : Row) (r : Int) (s : Nat) (d : Distance) (q b : Bool) :=
  wires (moving x s) r=control d q b

structure Transfer (x y : Row) (r : Int) (s : Nat) (d : Distance) (q b : Bool) : Prop where
  issued : Issued x r s d q b
  other : Issued y r s d q (!b)
  preserved : ∀ u≤s, ∀ i≤r, moving x u i=moving y u i

variable {x y : Row} {r j : Int} {q b : Bool} {s t : Nat} {d : Distance}

private theorem tick (x : Row) (r : Int) (s : Nat) :
    moving x (s+1) r=(moving x s r ^^ (wires (moving x s) r).1) ∧
    moving x (s+1) (r-1)=(moving x s (r-1) ^^ (moving x s r || (wires (moving x s) r).2)) := by
  rw [moving_step,moving_step,show r-1+1=r by omega,show r-1+2=r+1 by omega]
  exact ⟨rfl,rfl⟩

theorem Issued.direct_write (h : Issued x r s d q b) (a : direct d q=true) :
    moving x (s+1) r=(moving x s r ^^ (b ^^ sign d q)) ∧
    moving x (s+1) (r-1)=(moving x s (r-1) ^^ moving x s r) := by
  rw [(tick x r s).1,(tick x r s).2,h]
  simp [control,a]

theorem Issued.gated_write (h : Issued x r s d q b) (a : direct d q=false) :
    moving x (s+1) r=(!moving x s r) ∧
    moving x (s+1) (r-1)=(moving x s (r-1) ^^ (moving x s r || (b ^^ sign d q))) := by
  rw [(tick x r s).1,(tick x r s).2,h]
  simp [control,a]

private theorem lower (x y : Row) (s : Nat) (r : Int)
    (same : ∀ i≤r, moving x s i=moving y s i) (i : Int) (hi : i<r-1) :
    moving x (s+1) i=moving y (s+1) i := by
  rw [moving_step,moving_step,same _ (by omega),same _ (by omega),same _ (by omega)]

theorem Transfer.impact (h : Transfer x y r s d q b) :
    moving y (s+1) r=(moving x (s+1) r ^^ direct d q) ∧
    moving y (s+1) (r-1)=
      (moving x (s+1) (r-1) ^^ ((!direct d q) && (!moving x s r))) ∧
    ∀ i<r-1, moving x (s+1) i=moving y (s+1) i := by
  have old := h.preserved s (Nat.le_refl _)
  refine ⟨?_,?_,lower x y s r old⟩
  · rw [(tick y r s).1,(tick x r s).1,h.issued,h.other,old _ (by omega)]
    unfold control
    cases direct d q <;> cases b <;> cases sign d q <;> cases moving y s r <;> rfl
  rw [(tick y r s).2,(tick x r s).2,h.issued,h.other,old _ (by omega),old _ (by omega)]
  unfold control
  cases direct d q <;> cases b <;> cases sign d q <;> cases moving y s r <;>
    cases moving y s (r-1) <;> rfl

theorem Match.transfer (h : Match x y r t j q b) (e : r=j-↑d.val) :
    Transfer x y r (delay d q) d q b := by
  refine ⟨h.first.arrive e,h.other.arrive e,fun u hu => ?_⟩
  induction u with
  | zero => simpa using h.low
  | succ u ih =>
    have k := h.incoming e u hu
    have old := ih (by omega)
    intro i hi
    rcases show i=r ∨ i=r-1 ∨ i<r-1 by omega with eq|eq|lt
    · rw [eq,(tick x r u).1,(tick y r u).1,k,old _ (by omega)]
    · rw [eq,(tick x r u).2,(tick y r u).2,k,old _ (by omega),old _ (by omega)]
    exact lower _ _ _ _ old _ lt

def arrival (d : Distance) (q : Bool) (k : Nat) := 8*k+delay d (turn q k)

theorem Drive.issue (h : Drive x r t j q b) (k : Nat) (e : r=edge j k-↑d.val) :
    Issued x r (arrival d q k) d (turn q k) (carry q b k) := by
  rw [Issued,arrival,moving_add]
  exact (h.go k).arrive e

theorem Match.send (h : Match x y r t j q b) (k : Nat) (e : r=edge j k-↑d.val) :
    Transfer x y r (arrival d q k) d (turn q k) (carry q b k) := by
  have a := (h.go k (by omega)).transfer e
  refine ⟨h.first.issue k e,by rw [←opposite]; exact h.other.issue k e,fun u hu => ?_⟩
  by_cases z : 8*k≤u
  · rw [show u=8*k+(u-8*k) by omega]
    intro i hi
    rw [moving_add,moving_add]
    exact a.preserved _ (by unfold arrival at hu; omega) _ hi
  let v := u/8
  have l : v<k := by unfold v; omega
  have bound : r≤edge j v-13 := by unfold edge at *; omega
  have g := (h.go v (by omega)).quiet bound (u-8*v) (by unfold v; omega)
  intro i hi
  rw [show u=8*v+(u-8*v) by unfold v; omega,moving_add,moving_add]
  exact g i hi

theorem Drive.intervention (h : Drive x r t j q b) (k : Nat) (e : r=edge j k-↑d.val) :
    x (slot j q)=b ∧
    Transfer x (Seal.edit x (slot j q)) r (arrival d q k) d (turn q k) (carry q b k) := by
  have le : r≤j := by unfold edge at e; omega
  exact ⟨h.raw le,(h.compare le).send k e⟩

end Rule30.Quick.Seven.Library.Courier
