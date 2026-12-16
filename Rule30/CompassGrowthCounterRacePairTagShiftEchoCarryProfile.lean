import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryWall

/-!
Prepare the western field from x alone. Its future is always
the safe template. Recover its rightmost seven bits by the
uniqueness of predecessors with a fixed blank eastern tail.
The second input y will replace just one of these seven bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall
open Quick.Seven.Library.Steer.Back (repair restore)
open Double (power power_sweep)

def foundation (n : Nat) (x : Bool) := repair (fun _ => false) (date n) 11 (template x)
def bits (y x : Bool) : Nat := if x then (if y then 65 else 97) else (if y then 78 else 110)
def packed (q : Int) (w : Nat) : Row := fun i => w.testBit (i-q).toNat

variable {n d j w t : Nat} {x y : Bool} {p q : Int} {z u : Row}

theorem pack (q : Int) (w : Nat) : Switch.Strip (packed q w) q w := by
  intro i
  rw [packed,show (q+↑i-q).toNat=i by omega]

theorem returns (y x : Bool) : power 16 (bits y x)=bits y x := by
  cases y <;> cases x <;> decide +kernel

theorem advance (d k w : Nat) : power (d+k) w=power k (power d w) := by
  induction d generalizing w with
  | zero => rw [Nat.zero_add,power]
  | succ d ih => rw [Nat.succ_add,power,power,ih]

theorem periods (y x : Bool) (d t : Nat) :
    power (16*d+t) (bits y x)=power t (bits y x) := by
  induction d with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (16*d),Nat.add_assoc,advance,returns,ih]

theorem at_date (n : Nat) (y x : Bool) :
    power (date n) (bits y x)=power 1 (bits y x) := by
  rw [date_eq,periods]

theorem prepared (n : Nat) (x : Bool) :
    run (foundation n x) (date n)=template x ∧ Payload.clear (foundation n x) (edge n) := by
  have zero (u : Nat) : run (fun _ => false) u=fun _ => false := by
    induction u with
    | zero => rfl
    | succ u ih => rw [run,ih];rfl
  have h (i : Int) (l : 11<i) : template x i=run (fun _ => false) (date n) i := by
    rw [zero,template,if_neg (by omega),decide_eq_false (by omega)]
  obtain ⟨e,a⟩ := restore h
  have u := offset n
  exact ⟨e,fun q l => a 0 (by omega) q (by omega)⟩

theorem unique (a : ∀i>q,z i=u i) (h : ∀i≥p,Ruler.frame z t i=Ruler.frame u t i) :
    ∀i≥p,z i=u i := by
  have g (k : Nat) : ∀i≥p,q-↑k<i → z i=u i := by
    induction k with
    | zero => exact fun i _ l => a i (by omega)
    | succ k ih =>
      intro i l r
      by_cases e : z i=u i
      · exact e
      have m : Rightmost z u i := ⟨e,fun j s => ih j (by omega) (by omega)⟩
      exact ((Ruler.front m t).1 (h i l)).elim
  intro i l
  exact g (q-i+1).toNat _ l (by omega)

theorem final_strip (x : Bool) : Switch.Strip (template x) 5 (power 1 (bits x x)) := by
  intro i
  by_cases h : i<7
  · exact (by decide +kernel : ∀x : Bool,∀i : Fin 7,
      template x (5+↑i.val)=(power 1 (bits x x)).testBit i.val) x ⟨i,h⟩
  have r : power 1 (bits x x)<2^7 := by cases x <;> decide +kernel
  rw [template,if_neg (by omega),decide_eq_false (by omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem packed_clear (h : w<2^7) : Payload.clear (packed (p-6) w) p := by
  intro i c
  rw [packed]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

theorem updated (l : Switch.Strip (run z t) (p-6+↑t) (power t w)) :
    ∀i≥p-6,Ruler.frame z t i=Ruler.frame (packed (p-6) w) t i := by
  intro i c
  let j := (i-(p-6)).toNat
  have g := (pack (p-6) w).after t j
  rw [←power_sweep,show p-6+↑j=i by unfold j;omega] at g
  rw [g,Ruler.frame,show i+↑t=p-6+↑t+↑j by unfold j;omega]
  exact l j

theorem recover (a : Payload.clear z p) (h : w<2^7)
    (l : Switch.Strip (run z t) (p-6+↑t) (power t w)) :
    Switch.Strip z (p-6) w := by
  have e : ∀i>p,z i=packed (p-6) w i := by
    intro i c
    rw [a i c,packed_clear h i c]
  intro i
  exact (unique e (updated l) (p-6+↑i) (by omega)).trans (pack (p-6) w i)

theorem extract (n : Nat) (x : Bool) :
    Switch.Strip (foundation n x) (edge n-6) (bits x x) := by
  apply recover (t:=date n) (prepared n x).2 (by cases x <;> decide)
  rw [(prepared n x).1,at_date,show edge n-6+↑(date n)=5 by have := offset n;omega]
  exact final_strip x

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
