import Rule30.CompassBellCrestTempoFieldCarryCantoReturn

/-! The nineteen-cell Mast word normally appears six ticks after every stationary high-high launch. In either single trial it disappears after the selected launch and never returns. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def flag (r : Nat → Row) (t : Nat) := Mast.detector.fires (view (r t) (-8722))

variable {r : Nat → Row} {n t u k : Nat} {s : Bool}

theorem absent {x : Row} {z w : Nat} (h : Acorn.Reads x w z) (l : 13≤w)
    (q : Mast.probe 8 z=false) : ¬Mast.detector.fires x := by
  intro g
  have b := (Mast.test h (n:=8) l).mpr fun i v => Mast.mark.mp g i (by omega)
  rw [q] at b;contradiction

theorem firstQuiet (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    ¬flag (cut r (day n k) e) (day n k+1) := by
  rw [flag,cut,next,firstView]
  exact absent (start (hot h k) e false).2 (by decide) (by cases e <;> decide)

theorem silent (e : Bool) : ∀j : Fin 17,Mast.probe 8 (sim e (!e) j.val)=false := by
  cases e <;> decide +kernel

theorem off (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k≤t) :
    ¬flag (cut r (day n k) e) t := by
  by_cases b : day n k+18≤t
  · exact veto h k e b
  by_cases d : t=day n k
  · rw [d,flag,cut,earlier _ _ _ (by omega),(hot h k).hit (by decide)]
    decide
  by_cases a : t=day n k+1
  · rw [a];exact firstQuiet h k e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show day n k+1≤t by omega)
  rw [flag,cut,past _ _ _ _ (by omega)]
  exact absent (advance (hot h k) e (!e) (by omega)).2
    (safe e (!e) ⟨j,by omega⟩).1 (silent e ⟨j,by omega⟩)

theorem normally (h : Alto.Covered r n s) (l : origin n≤t) :
    flag r t ↔ s=true ∧ ∃i,t=day n i+6 := by
  rw [flag,(armed h l).hit (by unfold clock Alto.phase;omega)]
  apply and_congr_right
  intro _
  constructor
  · intro g
    exact ⟨(t-origin n)/14,by rw [date];unfold clock Alto.phase origin Alto.window period at *;omega⟩
  rintro ⟨i,rfl⟩
  rw [date]
  unfold clock Alto.phase origin Alto.window period;omega

theorem spatial (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : origin n≤t) :
    flag (cut r (day n k) e) t ↔ ∃i,i<k ∧ t=day n i+6 := by
  by_cases p : day n k≤t
  · exact iff_of_false (off h k e p) (by rintro ⟨i,b,g⟩;rw [date] at p g;omega)
  rw [flag,cut,earlier _ _ _ (by omega),←flag,normally h l,and_iff_right rfl]
  exact ⟨fun ⟨i,g⟩ => ⟨_,by rw [date] at p g;omega,g⟩,fun ⟨i,_,g⟩ => ⟨_,g⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
