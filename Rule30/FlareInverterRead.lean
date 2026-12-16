import Rule30.FlareInverter

/-! The first missing high now signals a low contact. Flipping just
the original contact toggles the decision one update later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
open DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {x y : Row} {a i j : Int} {t u n m : Nat}

theorem detects (x : Row) (t : Nat) (i : Int) :
    Column.detects (connect x t i) ↔ run x t i=false := by
  rw [connect,Pin.detects,inverted];simp

theorem permanent (h : run x t i=true) :
    ∀u,run (connect x t i) u 2=Column.Heartbeat.high 0 u := by
  have g : Armed (connect x t i) (site 0) := (Pin.ready _).ready (Pin.cover ..)
  exact Column.Heartbeat.forever g
    (mt (Column.equivalence g).mpr (mt (detects x t i).mp (by simp [h])))

theorem hit (h : run x t i=false) :
    Column.initialPair (connect x t i) (due t-1) ∧
    Column.Heartbeat.breaks (connect x t i) (due t) := by
  apply Pin.hit
  rw [inverted,h];rfl

theorem heard (x : Row) (t : Nat) (i : Int) (u : Nat) :
    Column.Heartbeat.breaks (connect x t i) u ↔ run x t i=false ∧ due t=u := by
  rw [connect,Pin.heard,inverted,due];simp

theorem before (x : Row) (t : Nat) (i : Int) (e : u<due t) :
    run (connect x t i) u 2=Column.Heartbeat.high 0 u := by
  cases b : run x t i
  · have g : Armed (connect x t i) (site 0) := (Pin.ready _).ready (Pin.cover ..)
    have f := ((Column.time g).mp (hit b).1)
    rw [show due t-1+2=due t+1 by unfold due Pin.due Pin.place;omega] at f
    exact (Column.Heartbeat.clock g f).2.1 _ e
  exact permanent b u

def changed (x : Row) (t : Nat) (i : Int) :=
  run (Quiet.Beam.veto (connect x t i) t (place t)) 1

theorem prior (x : Row) (t : Nat) (i a : Int) (h : a<Pin.place (t+1)) :
    changed x t i a=run (connect x t i) (t+1) a := by
  rw [changed,run,Rule30.step,run,run,Rule30.step]
  simp only [Quiet.Beam.veto,place,if_neg (by omega : a-1≠Pin.place (t+1)+1),
    if_neg (by omega : a≠Pin.place (t+1)+1),if_neg (by omega : a+1≠Pin.place (t+1)+1)]

theorem flipped (x : Row) (t : Nat) (i : Int) :
    Column.detects (changed x t i) ↔ run x t i=true := by
  have g := Pin.cover (Pin.install x t i) (t+1) (i-1)
  have q : Pin.Port (changed x t i) (Pin.place (t+1)) := by
    constructor
    · intro j l
      rw [prior _ _ _ _ (by omega)]
      exact g.1 _ l
    rw [←g.2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases z : j<9
    · rw [Center.word_bit _ _ z,Center.word_bit _ _ z,prior _ _ _ _ (by omega)]
      rfl
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt z)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r)]
  rw [Pin.listen q (Pin.ready _) (by unfold Pin.place;omega),
      show Pin.place (t+1)=place t-1 by unfold place;omega,changed,
      run,Rule30.step,run,localRule,
      show place t-1-1=place t-2 by omega,Int.sub_add_cancel,
      Quiet.Beam.veto,Quiet.Beam.veto,Quiet.Beam.veto,
      if_neg (by omega),if_neg (by omega),if_pos rfl,(control x t i).1,(control x t i).2,reads]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Inverter
