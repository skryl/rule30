import Rule30.CompassBellCrestTempoFieldCarryClaveExterior

/-! The redundant input realizes exactly the same three live pairs and oscillator criterion as the sparse encoding, including negative infinite trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {r : Nat → Row} {w : Word} {t k j i : Nat} {x y : Row} {b : Bool}

theorem ahead (a : ∀i : Int,0<i → x i=y i) (q : x 0=(y 0 ^^ b)) (t : Nat) :
    (∀i : Int,↑t<i → run x t i=run y t i) ∧ run x t t=(run y t t ^^ b) := by
  induction t with
  | zero => exact ⟨a,q⟩
  | succ t ih =>
    constructor
    · intro i l
      rw [run,run,Rule30.step,Rule30.step,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ (by omega)]
    rw [run,run,Rule30.step,Rule30.step,localRule,localRule,
      show (↑(t+1:Nat):Int)-1=↑t by omega,ih.2,ih.1 _ (by omega),ih.1 _ (by omega)]
    exact Bool.xor_right_comm _ _ _

theorem idealAt (h : Earlier w j) (l : t≤tick j) :
    run (ideal w 0) t=ideal w t := actual _ (fun _ a => prior h (by omega))

theorem trace (w : Word) : Driven (run (guarded.row w)) w := by
  rw [install]
  intro j h
  have q : ideal w (tick j) 0=(run base (tick j) 0 ^^ symbol w j) := by
    rw [zero,atTick]
  have f := ahead (fun i g => east w (tick j) i g) q
  constructor
  · intro t i _ l
    by_cases a : t<tick j
    · rw [idealAt h (by omega)]
      by_cases b : i=0
      · subst i
        rw [Int.natCast_zero,zero,prior h a,Bool.xor_false]
      exact east _ _ _ (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [run_add,run_add,idealAt h (Nat.le_refl _)]
    exact (f k).1 _ (by omega)
  intro i _
  rw [run_add,run_add,idealAt h (Nat.le_refl _)]
  exact (f i).2

theorem robust (w : Word) :
    Halts CTS.next marked (begin w) ↔ rings (guarded.row w) := (trace w).complete

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
