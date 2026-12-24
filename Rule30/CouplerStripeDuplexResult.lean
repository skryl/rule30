import Rule30.CouplerStripeDuplexSilence

/-! Two nonnegative counts are installed by one high on each lane.
On one common pair of alternating exteriors, the first physical
delivery compares them and determines the time to repair the head. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def pair (a b : Nat) : Code := fun j => (decide (j=a+1),decide (j=b+1))
def order (a b : Nat) : Bits := (decide (a≤b),decide (b≤a))
def system (a b n : Nat) := plant (pair a b) (n+1)
def arrival (a b : Nat) := 12+6*min a b

theorem inputs (a b n j : Nat) (l : j≤n) :
    let x := system a b n
    x (29+12*↑j)=decide (j=a) ∧ x (30+12*↑j)=decide (j=b) := by
  have p := fixes (pair a b) (show j+1≤n+1 by omega)
  rw [show origin (j+1)+6=29+12*↑j by unfold origin;omega,
    show origin (j+1)+7=30+12*↑j by unfold origin;omega] at p
  simpa only [system,pair,Nat.succ.injEq] using p

theorem earliest (a b : Nat) :
    First (pair a b) (min a b+1) ∧ pair a b (min a b+1)=order a b := by
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · intro j l
    simp [pair] <;> omega
  · simp [Active,pair] <;> omega
  simp [pair,order] <;> omega

theorem comparison (a b n : Nat) (la : a≤n) (lb : b≤n) :
    let x := system a b n
    let t := arrival a b
    let r := cap (n+1)
    Report x t ∧ read x t=order a b ∧
    Wait (run x t) (head (min a b+1)) (if a<b then 4 else if b<a then 6 else 8) ∧
    run x (t+4) (↑t+8)=decide (a<b) ∧
    run x (t+6) (↑t+8)=decide (a≠b) ∧
    (Span (run x (t+6)) (r-2) ↔ a=b) := by
  obtain ⟨h,u⟩ := earliest a b
  have l : min a b+1≤n+1 := by omega
  have z := h.finite l
  have w := h.widths l
  rw [u] at z
  dsimp only at w
  rw [u] at w
  have t : arrival a b=date (min a b+1) := by unfold arrival date;omega
  have f : delay (order a b)=(if a<b then 4 else if b<a then 6 else 8) := by
    simp [delay,order]
    repeat' first | omega | split
  have q : (!(order a b).2)=decide (a<b) := by
    rw [Bool.eq_iff_iff]
    simp [order] <;> omega
  have p : (!value (order a b))=decide (a≠b) := by
    rw [Bool.eq_iff_iff]
    simp [order,value] <;> omega
  have k : value (order a b)=true ↔ a=b := by simp [value,order] <;> omega
  dsimp only
  rw [t,←f,←q,←p,←k]
  exact ⟨z.report,z.decode,z.wait,z.second,z.both,w.2.2⟩

end Rule30.WriteChain.Duplex
