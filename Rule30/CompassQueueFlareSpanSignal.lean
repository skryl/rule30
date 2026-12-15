import Rule30.CompassQueueFlareSpan

/-! The generated symbol is exposed at tick 786. Changing just
that live head delays the ordinary return by 2112 ticks. No
prepared controller or later update drives either trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
open Rounds (walk cycle waits due)
open Fast (Top)
set_option exponentiation.threshold 1024
set_option maxRecDepth 5000

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem accepted : waits due 688 (fuel true)=true := by decide +kernel

def depart (z : Nat) : Nat → Nat
  | 0 => walk z 5 ^^^ 2^796
  | j+1 => Watched.tick (Rounds.edge (5+j)) (depart z j)

def test (z : Nat) := (cycle z%16==8) && waits due 808 (depart z 6)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5000000 in
theorem altered : waits test 71 (fuel true)=true := by decide +kernel

variable (n : Nat)

theorem positive : first (board n true) (7597+26*n) := by
  rw [show 7597+26*n=11*688+11+flightTime n by unfold flightTime;omega]
  exact Rounds.alarm (ready n true) (top n true) accepted

theorem negative : ¬rings (board n false) :=
  Rounds.silent (ready n false) (top n false) (by decide +kernel)

theorem earliest : firstLow (board n true) (site n) 688 :=
  Rounds.releaseAt (ready n true) (top n true) accepted

def pin := site n+796
def edit := Copy.flip (run (board n true) 786) (pin n)

theorem stable (t : Nat) (i : Int) (g : i+↑t<pin n) :
    run (edit n) t i=run (board n true) (786+t) i := by
  rw [run_add]
  apply light_cone
  intro j _ l
  rw [edit,Copy.flip,if_neg (by omega)]

theorem track {z : Nat} (a : Armed (run (board n true) (11*71)) (site n))
    (h : Top (run (board n true) (11*71)) (site n) z) (t : Nat) (l : t≤6) :
    Top (run (edit n) t) (site n) (depart z t) := by
  induction t with
  | zero =>
    have y := Rounds.path a h (by decide : 5≤11)
    rw [←run_add,show 11*71+5=786 by decide] at y
    intro i
    rw [run,edit,Copy.flip,y i,depart,Nat.testBit_xor,Nat.testBit_two_pow]
    split
    · rename_i q
      unfold pin at q
      rw [decide_eq_true (by omega),Bool.xor_true]
    rename_i q
    unfold pin at q
    rw [decide_eq_false (by omega),Bool.xor_false]
  | succ t ih =>
    rw [run,depart]
    apply Rounds.step _ (ih (by omega))
    intro i hi
    rw [stable _ _ _ (by unfold pin;omega),show 786+t=11*71+(5+t) by omega,run_add]
    exact (a.prefix (5+t) (by omega)).1 i hi

theorem delayed : first (edit n) (8923+26*n) := by
  obtain ⟨z,p,a,h,_⟩ := Rounds.through (ready n true) (top n true) altered
  rw [test,Bool.and_eq_true,beq_iff_eq] at p
  have g := a.rearmed ((Rounds.reading a h).trans p.1)
  rw [←run_add,show 11*71+11=786+6 by decide] at g
  have s : Armed (run (edit n) 6) (site n) := by
    constructor
    · intro i hi;rw [stable _ _ _ (by unfold pin;omega)];exact g.1 i hi
    rw [←g.2]
    have eq (j : Nat) (i : Int) (l : i+↑j+6<pin n) :
        Center.Reverse.word (run (edit n) 6) i j=
          Center.Reverse.word (run (board n true) (786+6)) i j := by
      induction j generalizing i with
      | zero => rw [Center.Reverse.word,Center.Reverse.word]
      | succ j ih =>
        rw [Center.Reverse.word,Center.Reverse.word,stable _ _ _ (by omega),ih _ (by omega)]
    exact eq _ _ (by unfold pin;omega)
  rw [show 8923+26*n=6+(11*808+11+flightTime n) by unfold flightTime;omega]
  apply first.shift (Rounds.alarm s (track n a h 6 (by decide)) p.2)
  intro t l
  have w := (positive n).2 (786+t) (by omega)
  unfold lit
  rw [stable _ _ _ (by unfold pin site;omega),stable _ _ _ (by unfold pin site;omega),
    stable _ _ _ (by unfold pin site;omega),stable _ _ _ (by unfold pin site;omega)]
  exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span
