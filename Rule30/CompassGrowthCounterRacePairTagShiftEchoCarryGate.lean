import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryProfile

/-!
The second input changes precisely one cell of the x-dependent
profile. At the test, the five adjacent detector bits are
1 0 0 (x exclusive-or y) 1. The first four moving positions
alone rule out premature alarms on either branch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall
open Double (power power_sweep)

def seed (n : Nat) (y x : Bool) :=
  Growth.replace (foundation n x) (edge n-1) (!y)

variable {n t : Nat} {y x : Bool} {z : Row} {i : Int}

theorem field (n : Nat) (y x : Bool) :
    Switch.Strip (seed n y x) (edge n-6) (bits y x) := by
  intro j
  rw [seed,Growth.replace,extract]
  by_cases e : j<7
  · have f := (by decide +kernel : ∀y x : Bool,∀j : Fin 7,
      (if j.val=5 then !y else (bits x x).testBit j.val)=(bits y x).testBit j.val) y x ⟨j,e⟩
    dsimp only at f
    simp only [show edge n-6+↑j=edge n-1 ↔ j=5 by omega]
    exact f
  have u (a b : Bool) : (bits a b).testBit j=false := by
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases a <;> cases b <;> decide :
      bits a b<2^7) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [if_neg (by omega),u,u]

theorem independent (n : Nat) (y x : Bool) :
    seed n y x (edge n-1)=(!y) ∧
    (∀i,i≠edge n-1 → seed n y x i=foundation n x i) ∧
    seed n (!y) x=Payload.flip (seed n y x) (edge n-1) := by
  refine ⟨by simp [seed,Growth.replace],fun i e => by simp [seed,Growth.replace,e],?_⟩
  funext i
  by_cases h : i=edge n-1 <;> simp [seed,Payload.flip,Growth.replace,h]

theorem strip_packet (h : Switch.Strip z (i-6) (bits y x)) : packet z i y x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro q l
    rw [show q=i-6+↑(q-(i-6)).toNat by omega,h]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases y <;> cases x <;> decide :
      bits y x<2^7) (Nat.pow_le_pow_right (by decide) (by omega)))
  · have p := h 6
    rw [show i-6+↑(6:Nat)=i by omega] at p
    rw [p];cases x <;> cases y <;> decide
  · have p := h 5
    rw [show i-6+↑(5:Nat)=i-1 by omega] at p
    rw [p];cases x <;> cases y <;> decide
  · have p := h 4
    rw [show i-6+↑(4:Nat)=i-2 by omega] at p
    rw [p];cases x <;> cases y <;> decide
  have p := h 3
  rw [show i-6+↑(3:Nat)=i-3 by omega] at p
  rw [p];cases x <;> cases y <;> decide

theorem launch (n : Nat) (y x : Bool) : packet (seed n y x) (edge n) y x :=
  strip_packet (field n y x)

theorem aligned (p : packet z (edge n) y x) :
    packet (run z (date n-3)) 8 y (x ^^ y) := by
  have b := ((stored (n:=block n) p).repeat 2).six
  rw [←run_add,←run_add,show (-6:Int)+↑(4*2:Nat)+6=8 by decide,
    show idle (block n)+(4*2+6)=date n-3 by unfold date;omega] at b
  exact b

theorem before (p : packet z (edge n) y x) (l : t<date n) :
    ¬detector.fires (run z t) := by
  intro h
  obtain ⟨_,_,a,b,c⟩ := (fires _).mp h
  have k := offset n
  have r : 3≤date n := by unfold date;omega
  by_cases f : t≤date n-3
  · have r := Payload.outside (Edge.empty p) t 9 (by omega)
    rw [r] at c
    contradiction
  have d := aligned p
  rcases show t=date n-3+1 ∨ t=date n-3+2 by omega with e|e
  · rw [e,run_add,show (7:Int)=8+1-2 by decide,d.half.two] at a
    contradiction
  rw [e,run_add,show (8:Int)=8+2-2 by decide,Edge.two d.xor] at b
  contradiction

theorem test_strip (n : Nat) (y x : Bool) :
    Switch.Strip (run (seed n y x) (date n)) 5 (power 1 (bits y x)) := by
  intro j
  have p := (field n y x).after (date n) j
  have k := offset n
  rw [Ruler.frame,←power_sweep,at_date,
    show edge n-6+↑j+↑(date n)=5+↑j by omega] at p
  exact p

theorem detects (p : Switch.Strip z 5 (power 1 (bits y x))) :
    detector.fires z ↔ (x ^^ y)=true := by
  rw [fires,show z 5=_ from p 0,show z 6=_ from p 1,show z 7=_ from p 2,
    show z 8=_ from p 3,show z 9=_ from p 4]
  cases x <;> cases y <;> decide +kernel

theorem diagonal (n : Nat) (x : Bool) : seed n x x=foundation n x := by
  have h := extract n x 5
  rw [show edge n-6+↑(5:Nat)=edge n-1 by omega,
    show (bits x x).testBit 5=(!x) by cases x <;> decide] at h
  funext i
  by_cases d : i=edge n-1
  · rw [d,h,(independent n x x).1]
  exact (independent n x x).2.1 i d

theorem no_alarm (n : Nat) (x : Bool) : ¬detector.eventually (seed n x x) := by
  rintro ⟨t,h⟩
  by_cases e : t<date n
  · exact before (launch n x x) e h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [diagonal,run_add,(prepared n x).1] at h
  exact quiet x ⟨u,h⟩

theorem verdict (n : Nat) (y x : Bool) :
    detector.eventually (seed n y x) ↔ (x ^^ y)=true := by
  constructor
  · intro h
    by_cases e : x=y
    · subst y;exact (no_alarm n x h).elim
    exact (by decide : ∀x y : Bool,x≠y → (x ^^ y)=true) x y e
  exact fun h => ⟨_,(detects (test_strip n y x)).mpr h⟩

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
