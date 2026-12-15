import Rule30.TwoNineAlarm

/-! Finite common exteriors. At fixed duration, the command pins
have input-independent positions and the detector never moves. -/
namespace Rule30.Two.Feedback.Nine.Alarm
open Rotor.Front
open Rotor.Front.Pair.Compass.DoubleTape
set_option Elab.async false

def width (d : Device) := 13+6*turns d

def encoder (d : Device) (f : State → Bool) :=
  Remote.encode (width d) (fun w => start d f (Port.xField w) (Port.yField w)) (fun _ => ticks d)

theorem blank (d : Device) (f : State → Bool) (x y : Trit) (j : Int)
    (hi : width d≤j) : start d f x y j=false := by
  unfold width at hi
  rw [start,shift,seed,if_neg (by omega),if_neg (by omega)]

theorem built (d : Device) (f : State → Bool) (w : List Bool) :
    (encoder d f).row w=input d f (Port.xField w) (Port.yField w) :=
  Remote.physical (p:=fun v => start d f (Port.xField v) (Port.yField v))
    (T:=fun _ => ticks d) w (terminal _ _ _ _) (blank _ _ _ _)

theorem encoded (d : Device) (f : State → Bool) (x y : Trit) :
    (encoder d f).row (Port.pairBits x y)=input d f x y := by
  rw [built,(Port.fields x y).1,(Port.fields x y).2]

theorem size (d : Device) (f : State → Bool) (w : List Bool) :
    331*turns d+2126≤((encoder d f).data w).length ∧
    ((encoder d f).data w).length≤331*turns d+2226 := by
  simp only [encoder,Remote.encode,List.length_ofFn]
  have b := Remote.linear (width d) (ticks d)
  unfold width ticks at *
  omega

theorem anchored (d : Device) (f : State → Bool) (w : List Bool) :
    10<(encoder d f).start w := by
  simp only [encoder,Remote.encode,Remote.cut,Remote.origin,Remote.site,Remote.index]
  omega

theorem relative (d : Device) (f : State → Bool) (x y : Trit) (j : Int) :
    input d f x y j=seed d f x y (j-home d) := by
  rw [input,start,shift,shift];congr 1;unfold home;omega

theorem common (d : Device) (f : State → Bool) (x y u v : Trit) (j : Int)
    (a : j≠home d+2) (b : j≠home d+5) (c : j≠home d+7) (e : j≠home d+4) :
    input d f x y j=input d f u v j := by
  rw [relative,relative]
  by_cases h : j-home d<0
  · rw [seed,seed,if_pos h,if_pos h]
  have r := Port.common (Port.schedule (fun _ => id)) x y u v (j-home d)
    (by omega) (by omega) (by omega) (by omega)
  simp only [seed,if_neg h]
  simpa only [Port.input,if_neg h] using r

theorem pins (d : Device) (f : State → Bool) (x y : Trit) :
    input d f x y (home d+2)=decide (x=1) ∧ input d f x y (home d+5)=decide (x=2) ∧
    input d f x y (home d+7)=decide (y=1) ∧ input d f x y (home d+4)=decide (y=2) := by
  have u (n : Int) : home d+n-home d=n := by omega
  simp only [relative,u]
  exact Port.literal (Port.schedule (fun _ => id)) x y

theorem issue (d : Device) (f : State → Bool) (x y : Trit) (t : Nat) :
    Remote.Beat.firstAt (Remote.Beat.six ((encoder d f).row (Port.pairBits x y))) t ↔
      t=date d-31 ∧ f (result d x y)=true := by
  rw [encoded,first]

end Rule30.Two.Feedback.Nine.Alarm
