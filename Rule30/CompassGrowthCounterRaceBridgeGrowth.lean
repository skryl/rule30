import Rule30.CompassGrowthCounterRaceBridgeHistory

/-!
Every subsequent zero is detected by a pebble. The active
direction alternates and the number of units grows by one
at each turn. This uses no resets, new input or bound on the
continuation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
open ForwardLoom.Scale (detector)

def direction : Nat → Bool
  | 0 => false
  | j+1 => !direction j

def epoch (x q : Nat) : Nat → Nat
  | 0 => visit x q+1+1
  | j+1 => epoch x q j+286*(q+j)+1+286

def origin (p : Int) (q : Nat) : Nat → Int
  | 0 => goal true p q
  | j+1 => goal (direction j) (origin p q j) (q+j+1)

variable {x y m i t q r n : Nat} {d : Bool} {p u : Int} {z : Row}

theorem passes (v : Visit p z x q t (back d n 0) (reading d u n 0)) (l : i≤n) :
    Visit p z x q (t+286*i) (back d n i) (reading d u n i) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    have h : i<n := by omega
    have g := (ih (by omega)).step (fun e => by cases e) (back_step _ h) (back_read _ _ _ h)
    have w := g.step (fun e => by cases e) (give_step _ _ _) (give_write _ _ _ _ _)
    rwa [show t+286*i+1+285=t+286*(i+1) by omega] at w

theorem growing (a : Valid p x q r z) (l : 0<q) (j : Nat) :
    Visit p z x q (epoch x q j) (back (direction j) (q+j) 0)
      (reading (direction j) (origin p q j) (q+j) 0) := by
  induction j with
  | zero => exact continuing a l
  | succ j ih =>
    have v := passes ih (Nat.le_refl _)
    have g := v.step (fun e => by cases e) (more_step _ _) (back_zero _ _ _ _)
    exact g.step (fun e => by cases e) (bonus_step _ _) (bonus_write _ _ _ _)

theorem installed (h : x≤y) (b : y≤m) :
    Valid (port m) x (y-x) (report m x) (code.row (input m x y)) := by
  rw [encoded (by omega) b]
  exact valid h (by omega)

theorem initial (h : x≤y) (b : y≤m) :
    simulation.Rel (down x y 0) (code.row (input m x y)) := by
  have a := enter (installed h b)
  rw [Nat.add_sub_of_le h] at a
  exact ⟨_,a⟩

theorem realizes (h : x≤y) (b : y≤m) :
    Halts single done (down x y 0) ↔ detector.eventually (code.row (input m x y)) :=
  simulation.correct (initial h b)

theorem event (h : x≤y) (b : y≤m) (t : Nat) :
    detector.fires (run (code.row (input m x y)) t) ↔ t=report m x ∧ x=y := by
  rw [encoded (by omega) b,Bridge.exact (by omega) h]

theorem outcome (h : x≤y) (b : y≤m) :
    Halts single done (down x y 0) ↔ x=y := by
  rw [realizes h b]
  constructor
  · rintro ⟨t,f⟩
    exact ((event h b t).mp f).2
  exact fun e => ⟨_,(event h b _).mpr ⟨rfl,e⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Bridge
