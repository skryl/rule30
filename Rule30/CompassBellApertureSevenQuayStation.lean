import Rule30.CompassBellApertureSevenQuayRun

/-!
Both the binary CTS and the two-sided Rule 30 preparation start
at time zero. All the early unmarked one-head visits are included.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
open Well (scanner Config Fires)
open Harbor (detector out due)
open Spring (Controls unedited)

def input (m : Nat) (b : Bool) := b::List.replicate (lead m-1) false
def source (m : Nat) (b : Bool) := initial machine (controller m b) (seed m)

theorem encoded (m : Nat) (b : Bool) : Harbor.code.row (input m b)=row m b := by
  have l : (input m b).length=lead m := by simp [input,lead]
  rw [Harbor.encoded,l]
  rfl

theorem station (m : Nat) (b : Bool) :
    let σ := machine
    let s := Harbor.code.row (input m b)
    let y := iterateSource CTS.next (source m b)
    ∃ j : Nat → Nat, (∀ n l,n<l → j n<j l) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧
        Linked σ (controller m b) (15*n) (run s (15*n)) (y (t n))) ∧
      (∀ n,(source m b).tape.length≤j n ∧ Fires σ (out s n) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ detector.fires (run s (due n))) ∧
      (∀ u,detector.fires (run s u) ↔ ∃ n,u=due n ∧ (scanner σ).Mark (y (j n))) := by
  rw [encoded]
  exact (ordinary m b).ordinary (placed m b) machine

def startIndex (m : Nat) (b : Bool) := m+1+(if b then 0 else 1)

theorem dormant (m : Nat) (b : Bool) {n : Nat} (h : n<startIndex m b) :
    out (row m b) n=false := by
  by_cases l : n≤m
  · exact due_early _ _ l
  cases b
  · rw [show n=m+1+0 by simp [startIndex] at h;omega,due_late];rfl
  simp [startIndex] at h;omega

theorem starts (m : Nat) (b : Bool) : out (row m b) (startIndex m b)=true := by
  rw [startIndex,due_late]
  cases b <;> rfl

theorem first (m : Nat) (b : Bool) :
    let σ := machine
    let s := row m b
    let y := iterateSource CTS.next (source m b)
    let l := startIndex m b
    ∃ j : Nat → Nat, (∀ n k,n<k → j n<j k) ∧
      (∀ n<l,(source m b).tape.length≤j n ∧ (y (j n)).phase.val=0 ∧
        (y (j n)).tape.head?=some true ∧ out s n=false) ∧
      ((scanner σ).Mark (y (j l)) ∧ ∀ i<j l, ¬(scanner σ).Mark (y i)) ∧
      (detector.fires (run s (due l)) ∧ ∀ i<due l,¬detector.fires (run s i)) := by
  obtain ⟨j,h,_,_,p,k0,q⟩ := station m b
  rw [encoded] at p q
  let y := iterateSource CTS.next (source m b)
  let l := startIndex m b
  have z (n : Nat) : (Well.scanner machine).Mark (y (j n)) ↔ out (row m b) n=true :=
    (p n).2.mark
  have a : (Well.scanner machine).Mark (y (j l)) := (z l).mpr (starts m b)
  refine ⟨j,h,?_,⟨a,?_⟩,(q _).mpr ⟨_,rfl,a⟩,?_⟩
  · intro n f
    have d := dormant m b f
    exact ⟨(p n).1,(congrArg Fin.val (p n).2.1).trans
      ((portNumber _).trans (by rw [d];rfl)),(p n).2.2.1,d⟩
  · intro i l0 e
    obtain ⟨k,rfl,g⟩ := (k0 i).mp e
    change j k<j l at l0
    have w : k<l := by
      rcases Nat.lt_trichotomy k l with v|v|v
      · exact v
      · subst k;omega
      have := h _ _ v;omega
    exact Bool.false_ne_true ((dormant _ _ w).symm.trans ((z k).mp e))
  intro i d e
  obtain ⟨n,rfl,g⟩ := (q i).mp e
  have w : n<l := by unfold due at d;omega
  exact Bool.false_ne_true ((dormant _ _ w).symm.trans ((z n).mp g))

end Rule30.Watched.Control.Seven.Edge.Quay
