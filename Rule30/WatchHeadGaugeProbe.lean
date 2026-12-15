import Rule30.WatchHeadGaugeDue

/-! A local zero-dependent address choice. The balance at the port
is a countdown in units of 15 ticks. Repeated positive samples leave
the entire waiting data and controller fields available at the next
sample. A zero sample instead releases the next operation. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def Port (x : Row) (j : Int) (k : Nat) (q : Bool) (s : Tape) :=
  Due x j (15*k) q s

def Probe (x : Row) (j : Int) (k : Nat) :=
  x j=false ∧ x (j+1)=decide (k=0) ∧
  x (j-1)=true ∧ x (j-2)=true ∧ x (j-3)=false ∧
  frame x 1 j=true ∧ frame x 2 j=false

variable {x : Row} {j : Int} {q : Bool} {s : Tape} {k : Nat}

theorem Port.opened (h : Port x j 0 q s) : Live x j q s := by
  simpa only [Nat.mul_zero,origin] using h.ready

theorem Port.waiting (h : Port x j (k+1) q s) :
    Port (frame x 15) j k q s := by
  have a := h.advance 15 (by omega)
  rwa [show 15*(k+1)-15=15*k by omega] at a

theorem Port.fresh (h : Port x j k q s) : Deck x j 8 s := by
  cases k with
  | zero => exact h.opened.2
  | succ n =>
    obtain ⟨p,m,_,v⟩ := h.earlier 0 (by omega)
    rw [origin] at v
    exact v.phase (by omega)

theorem Port.probe (h : Port x j k q s) : Probe x j k := by
  have f := trim h.fresh
  have a : x (j-1)=true := by
    rw [show j-1=j-8+↑(7:Nat) by omega,←f _ (by decide)]
    decide +kernel
  have b : x (j-2)=true := by
    rw [show j-2=j-8+↑(6:Nat) by omega,←f _ (by decide)]
    decide +kernel
  have c : x (j-3)=false := by
    rw [show j-3=j-8+↑(5:Nat) by omega,←f _ (by decide)]
    decide +kernel
  refine ⟨?_,?_,a,b,c,?_,?_⟩
  · cases k with
    | zero =>
      have w := h.opened.1 0 (by decide)
      cases q <;> simpa [marker] using w.symm
    | succ n =>
      obtain ⟨p,r,u,_⟩ := h.earlier 0 (by omega)
      simpa only [origin,HeadLift.beat,show p%15=8 by omega] using u.1
  · cases k with
    | zero =>
      have w := h.opened.1 1 (by decide)
      cases q <;> simpa [marker] using w.symm
    | succ n =>
      obtain ⟨p,r,u,_⟩ := h.earlier 0 (by omega)
      have g := u.2
      simp only [origin,HeadLift.drive,show p%15=8 by omega] at g
      change (_ || _)=false at g
      exact (Bool.or_eq_false_iff.mp g).2
  · cases k with
    | zero =>
      have e := Quad.Glider.after h.opened.1 1 (m:=1) (by decide) 0 (by decide)
      simp only [Int.natCast_zero,Int.add_zero] at e
      rw [←e]
      cases q <;> decide +kernel
    | succ n =>
      obtain ⟨p,r,u,_⟩ := h.earlier 1 (by omega)
      simpa only [HeadLift.beat,show p%15=9 by omega] using u.1
  · cases k with
    | zero =>
      have e := Quad.Glider.after h.opened.1 2 (m:=1) (by decide) 0 (by decide)
      simp only [Int.natCast_zero,Int.add_zero] at e
      rw [←e]
      cases q <;> decide +kernel
    | succ n =>
      obtain ⟨p,r,u,_⟩ := h.earlier 2 (by omega)
      simpa only [HeadLift.beat,show p%15=10 by omega] using u.1

end Rule30.HeadGauge
