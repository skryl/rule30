import Rule30.ForwardLoomBeamOpening

/-! Once the current register and its remaining instructions
agree, the history of the higher sites is irrelevant for the
sensor, right through the return to permanent stock. -/
namespace Rule30.ForwardLoom.Beam
open HiddenTile.Holly (Phase Held)
open HiddenTile.Holly.Home.Nine

def Suffix (x : Row) (f : Feed) (i : Phase) (n k : Nat) :=
  Held x (Selvedge.roll (Selvedge.quiet f n) (Selvedge.clocks n) k (Selvedge.count n-k))
    (state (Selvedge.quiet f n) 0 i k)

variable {x y : Row} {f : Feed} {i : Phase} {n k : Nat}

theorem Suffix.next (g : Suffix x f i n k) (a : k<Selvedge.count n) :
    Suffix (run x period) f i n (k+1) := by
  unfold Suffix at *
  rw [show Selvedge.count n-k=Selvedge.count n-(k+1)+1 by omega,Selvedge.roll] at g
  rw [state,Nat.zero_add]
  exact returned g

theorem Suffix.shift (g : Suffix x f i n k) (j : Nat) (a : k+j≤Selvedge.count n) :
    Suffix (run x (period*j)) f i n (k+j) := by
  induction j with
  | zero => exact g
  | succ j ih =>
    rw [Nat.mul_succ,run_add,←Nat.add_assoc]
    exact (ih (by omega)).next (by omega)

theorem Suffix.send (g : Suffix x f i n k) (j : Nat) (a : k+j<n)
    (h : active (f (k+j)) (state f 0 i (k+j))) :
    detector.fires (run x (anchor j)) := by
  have z := g.shift j (by have := Selvedge.fits n;omega)
  unfold Suffix at z
  rw [show Selvedge.count n-(k+j)=Selvedge.count n-(k+j+1)+1 by
    have := Selvedge.fits n;omega,Selvedge.roll,Selvedge.kept _ _ _ _ (by omega),
    Selvedge.quiet,if_pos a] at z
  rw [anchor,run_add]
  exact emitted z h

theorem Suffix.same (g : Suffix x f i n k) (h : Suffix y f i n k)
    (e : k≤Selvedge.count n) (t : Nat) : run x t sensor=run y t sensor := by
  induction t using Nat.strongRecOn generalizing x y k with
  | ind t ih =>
    by_cases l : k=Selvedge.count n
    · unfold Suffix at g h
      rw [l,Nat.sub_self,Selvedge.roll] at g h
      exact Selvedge.Safe.same ⟨(Selvedge.padding n).1,g⟩ ⟨(Selvedge.padding n).1,h⟩ _
    by_cases a : t<period
    · unfold Suffix at g h
      rw [show Selvedge.count n-k=Selvedge.count n-(k+1)+1 by omega,Selvedge.roll] at g h
      by_cases b : t=1438
      · rw [show t=952+486 by omega,listen g _ (by decide),listen h _ (by decide)]
      exact sameRest g h (by unfold period at a;omega) b
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [run_add,run_add y]
    exact ih s (by unfold period;omega) (g.next (by omega)) (h.next (by omega)) (by omega)

theorem Suffix.compare (g : Suffix x f i n k) (h : Selvedge.Ready y f i n)
    (l : k≤Selvedge.count n) (s : Nat) :
    run x s sensor=run y (period*k+s) sensor := by
  rw [run_add]
  exact g.same (h.atTick k l) l s

theorem Suffix.hears (g : Suffix x f i n k) (h : Selvedge.Ready y f i n)
    (l : k≤Selvedge.count n) (s : Nat) :
    found x s ↔ Selvedge.dates f i n (period*k+s) := by
  rw [←(h.alarm _).1]
  unfold found
  simp only [Nat.add_assoc,g.compare h l]

end Rule30.ForwardLoom.Beam
