import Rule30.LampStopBorrowDock

/-!
The stationary detector also gives a fixed western background for
every upstream compiler. Four alternating target cells force each
sufficiently western predecessor cell, independent of all other sites.
-/
namespace Rule30.LampStop.Borrow.Landing
open Grid.Revisit.PhaseCounter
open HiddenTile.Restart (base Past)

private theorem four : ∀a b c d e f p,
    localRule a b c=(!p) → localRule b c d=p →
    localRule c d e=(!p) → localRule d e f=p → a=p := by decide +kernel

theorem previous {x : Row} {j : Int} (h : Past (Rule30.step x) j) :
    Past x (j-4) := by
  intro i l
  have a := h (i+1) (by omega)
  have b := h (i+2) (by omega)
  have c := h (i+3) (by omega)
  have d := h (i+4) (by omega)
  have q : decide ((i+1)%2=0)=(!decide (i%2=0)) := by
    by_cases e : i%2=0
    · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
    rw [decide_eq_false e,decide_eq_true (by omega)];rfl
  rw [Rule30.step,show i+1+1=i+2 by omega,show i+1-1=i by omega,q] at a
  rw [Rule30.step,show i+2+1=i+3 by omega,show i+2-1=i+1 by omega,show (i+2)%2=i%2 by omega] at b
  rw [Rule30.step,show i+3+1=i+4 by omega,show i+3-1=i+2 by omega,show (i+3)%2=(i+1)%2 by omega,q] at c
  rw [Rule30.step,show i+4+1=i+5 by omega,show i+4-1=i+3 by omega,show (i+4)%2=i%2 by omega] at d
  exact four (x i) (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4)) (x (i+5)) _ a b c d

theorem backwards {x : Row} {j : Int} {m : Nat} (h : Past (run x m) j) :
    Past x (j-4*↑m) := by
  induction m generalizing j with
  | zero => simpa [run] using h
  | succ m ih =>
    rw [show j-4*↑(m+1:Nat)=j-4-4*↑m by omega]
    exact ih (previous h)

def limit (d m : Nat) := base (HiddenTile.Turn.extent (Dock.size d) 78)-4*↑m

theorem Boundary.past {x : Row} {d m : Nat} {b : Bool} (a : Boundary x d m b) :
    Past x (limit d m) := by
  apply backwards
  have p : Past (Dock.terminal d) (base (HiddenTile.Turn.extent (Dock.size d) 78)) :=
    HiddenTile.Turn.west (Dock.size d) [Dock.invert]
  intro i h
  have e : i<Dock.port d := by
    simp only [base,Dock.port,HiddenTile.Turn.origin,HiddenTile.Turn.port,
      HiddenTile.Buffer.center] at h ⊢
    omega
  rw [a.west i e,p i h]

end Rule30.LampStop.Borrow.Landing
