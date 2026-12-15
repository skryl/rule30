import Rule30.CompassQueueFlareColumnEdit

/-! Include the entire prefix on a diagnostic run and, in particular,
the temporal window crossing the instant of the change. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Bell.Crest.Scan.Relay (Contact)

def after (x : Row) (t : Nat) := Copy.flip (run x t) 10

def sampled (x : Row) (t i : Nat) :=
  if i<t then run x i 2 else run (after x t) (i-t) 2

def editedPair (x : Row) (t i : Nat) :=
  sampled x t i=false ∧ sampled x t (i+1)=false

def reverses (x : Row) (t : Nat) (marked : Prop) :=
  (marked → ∀ i,¬editedPair x t i) ∧
  (¬marked → editedPair x t (t+14) ∧ ∀ i<t+14, ¬editedPair x t i)

variable {x : Row} {t i : Nat} {m : Prop}

theorem previous (l : i ≤ t) : sampled x t i=run x i 2 := by
  rcases Nat.eq_or_lt_of_le l with rfl|d
  · simp [sampled,after,run,Copy.flip]
  rw [sampled,if_pos d]

theorem past (l : i<t) : editedPair x t i ↔ pair x i := by
  rw [editedPair,previous (by omega),previous (by omega)];rfl

theorem future (l : t≤i) : editedPair x t i ↔ pair (after x t) (i-t) := by
  simp only [editedPair,sampled,pair,if_neg (Nat.not_lt.mpr l),
    if_neg (show ¬i+1<t by omega),show i+1-t=i-t+1 by omega]

theorem splice (p : ∀ j<t, ¬pair x j)
    (a : m → ¬detects (after x t)) (b : ¬m → initialPair (after x t) 14) :
    reverses x t m := by
  constructor
  · intro u i l
    by_cases e : i<t
    · exact p _ e ((past e).mp l)
    exact a u ⟨_,(future (by omega)).mp l⟩
  intro u
  refine ⟨(future (by omega)).mpr ?_,?_⟩
  · rw [Nat.add_sub_cancel_left];exact (b u).1
  intro i r l
  by_cases e : i<t
  · exact p _ e ((past e).mp l)
  exact (b u).2 (i-t) (by omega) ((future (by omega)).mp l)

theorem intervention {j : Nat} (h : Armed x (site 0))
    (z : ∀ i<t+16,¬lit (run x i)) (eq : t=j+2)
    (c : Contact (run x j) (run x j 12)) (r : run x j 12=false ↔ m)
    (g : m → Cut.PulseAt (run x j) 9 false) : reverses x t m := by
  apply splice (fun i l => quiet h (fun v u => z v (by omega)))
  · intro y
    rw [after,eq,run_add]
    exact veto (g y)
  intro y
  have s : run x j 12=true := by rw [←Bool.not_eq_false];exact mt r.mp y
  rw [s] at c
  rw [after,eq,run_add]
  exact force c false

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
