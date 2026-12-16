import Rule30.FlarePinVeto

/-! A single physical toggle can determine a verdict through arbitrarily
many open sites. The edit is applied once, exactly at the contact. To
reuse the unedited alarm theorem, represent its stationary movie by
a preimage. This is only a witness for the proof about the movie. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Quick.Seven.Library.Steer.Back (repair restore)
set_option Elab.async false
variable {x : Row} {a j : Int} {t d u : Nat}

def Open (x : Row) (t : Nat) (a : Int) (d : Nat) :=
  ∀u<d,run x (t+u) (a-↑u-1)=false

/-- Direct measurement with a physical edit at t. -/
def movie (x : Row) (t : Nat) (a : Int) (v : Nat) :=
  if v<t then run x v 2 else run (veto x t a) (v-t) 2

def witness (x : Row) (t : Nat) (a : Int) := repair x t a (veto x t a)

theorem splice (x : Row) (t : Nat) (a : Int) :
    run (witness x t a) t=veto x t a :=
  (restore (x:=x) (t:=t) (r:=a) (y:=veto x t a)
    (fun i h => by rw [veto,if_neg (by omega)])).1

theorem west (l : j<a-↑u) :
    run (witness x t a) (t+u) j=run x (t+u) j := by
  rw [run_add,run_add,splice]
  apply light_cone
  intro i f g
  rw [veto,if_neg (by omega)]

theorem carries (h : Open x t a d) (l : u≤d) :
    run (witness x t a) (t+u) (a-↑u)=(!run x (t+u) (a-↑u)) := by
  induction u with
  | zero => simp [splice,veto]
  | succ u ih =>
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show a-↑(u+1:Nat)=a-↑u-1 by omega,Int.sub_add_cancel,
      west (by omega),west (by omega),ih (by omega),h u (by omega)]
    simp [localRule]

theorem retained (w : Port (run x (t+d)) (a-↑d)) :
    Port (run (witness x t a) (t+d)) (a-↑d) := by
  constructor
  · intro j l
    rw [west (by omega)]
    exact w.1 _ l
  rw [←w.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases z : i<9
  · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,west (by omega)]
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g)]

theorem measured (w : Port (run x (t+d)) (a-↑d)) (f : Fits (t+d) (a-↑d)) (u : Nat) :
    movie x t a u=run (witness x t a) u 2 := by
  rw [movie]
  split
  · next l =>
    have g := f.exterior w (show u≤t+d by omega)
    have k := f.exterior (retained w) (show u≤t+d by omega)
    rw [g _ (by decide),k _ (by decide)]
  next l =>
    rw [←splice x t a,←run_add,Nat.add_sub_of_le (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage
