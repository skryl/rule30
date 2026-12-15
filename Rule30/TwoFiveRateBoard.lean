import Rule30.TwoFiveRateTape

/-!
The two natural inputs select a finite installation with common
periodic exteriors. The same initial command bank serves either
outcome of the live test at tick nine.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Recurrent Recurrent.Line Wall

def fixed (x y : Nat) := (device x y).board 2
def delay (x y : Nat) := (device x y).delay
def rate (y : Nat) (edit : Bool) := decide (y≠0) ^^ edit
def site (x y : Nat) := origin (device x y) (delay x y)-1
def cut (x y : Nat) (edit : Bool) :=
  picked (fixed x y) (delay x y) (device x y) edit
def entry (x y : Nat) (edit : Bool) := run (cut x y edit) 30

def reader (w : List Bool) := device (Feedback.args w).1 (Feedback.args w).2.1
def encoding := Device.encode reader 2

theorem loaded (x y : Nat) : encoding.row (Feedback.input x y false)=fixed x y := by
  rw [encoding,Device.encoded,reader,Feedback.args_input]
  rfl

theorem normal (x y : Nat) : entry x y false=run (fixed x y) 39 := by
  rw [show 39=9+30 by rfl,run_add]
  rfl

theorem change (x y : Nat) (j : Int) :
    cut x y true j ≠ run (fixed x y) 9 j ↔ j=site x y := toggle_one _ _ _

theorem launch_ready (x y : Nat) :
    Ready (fixed x y) (delay x y) (device x y) 2 :=
  from_live (Device.start _ _ _) (Device.guarded _)

theorem opening (x y : Nat) (edit : Bool) :
    run (fixed x y) 9 (site x y)=decide (y=0) ∧
    Forward (entry x y edit) (delay x y) (inventory x (y-1)) x (rate y edit) ∧
    ∀ t<30, ¬detector.fires (run (cut x y edit) t) := by
  have a := (device x y).guarded
  have c : (body x (y-1)).Clear (delay x y) := by
    apply Device.generous
    rw [device,launch,Device.cost_seq]
    omega
  obtain ⟨i,j,k⟩ := mount (decide (y≠0)) (body x (y-1)) (delay x y) edit a c
  have z : (!decide (y≠0))=decide (y=0) := by simp
  exact ⟨i.trans z,⟨Nat.le_add_right _ _,Nat.le_refl _,j⟩,k⟩

theorem result (w : Stock) (m e : Nat) (b p : Bool) :
    (ret w m e).action (cue b p)=0 ↔ amount b m e%2=p.toNat := by
  induction m generalizing p with
  | succ m ih =>
    rw [ret,copies,Device.apply_seq,(cause b p).2.2.1]
    have i := ih (!p)
    rw [ret] at i
    rw [i]
    unfold amount
    cases p <;> simp <;> omega
  | zero =>
    induction e generalizing p with
    | zero =>
      rw [done w 0 0 b p (by cases b <;> rfl)]
      cases b <;> cases p <;> decide
    | succ e ih =>
      rw [ret,copies,copies,Device.apply_seq,(cause b p).2.2.2.1]
      have i := ih (p ^^ b)
      rw [ret,copies] at i
      rw [i]
      cases p <;> cases b <;> simp [amount] <;> omega

theorem outcome (w : Stock) (n : Nat) (b : Bool) :
    (outward w n).action (supply b)=0 ↔ w.total b%2=0 := by
  induction n with
  | zero =>
    rw [outward,copies,Device.apply_seq,(cause b false).2.1,result]
    rfl
  | succ n ih =>
    rw [outward,copies,Device.apply_seq,(cause b false).1]
    exact ih

def totalY (x y : Nat) (edit : Bool) := y-1+weight (rate y edit) x

theorem at_entry (x y t : Nat) (edit : Bool) :
    detector.fires (run (entry x y edit) t) ↔
      t=date (body x (y-1)) (delay x y) ∧ totalY x y edit%2=0 := by
  have f := (opening x y edit).2.1.ready
  rw [f.signal,outcome,total]
  rfl

theorem pulse (x y t : Nat) :
    detector.fires (run (fixed x y) t) ↔
      t=(device x y).date ∧ totalY x y false%2=0 := by
  rw [(launch_ready x y).signal]
  refine and_congr Iff.rfl ?_
  rw [device,launch,Device.apply_seq]
  have h : ∀ b, (Device.ask b).action 2=supply b := by decide
  rw [h,body,outcome,total,totalY,rate,Bool.xor_false]

theorem switched (x y t : Nat) :
    detector.fires (run (cut x y true) t) ↔
      9+t=(device x y).date ∧ totalY x y true%2=0 := by
  have e : (device x y).date=39+date (body x (y-1)) (delay x y) := by
    change 13*((device x y).turns+delay x y)+4=_
    rw [device,launch_width,date]
    omega
  by_cases h : t<30
  · exact iff_of_false ((opening x y true).2.2 t h) (by omega)
  rw [show t=30+(t-30) by omega,run_add]
  change detector.fires (run (entry x y true) (t-30)) ↔ _
  rw [at_entry,e]
  exact and_congr (by omega) Iff.rfl

theorem reverses (x y : Nat) (o : x%2=1) :
    detector.eventually (cut x y true) ↔ ¬detector.eventually (fixed x y) := by
  have l : 9≤(device x y).date := by unfold Device.date Device.turns;omega
  simp only [Detector.eventually,switched,pulse,exists_eq_left,totalY,rate,weight,amount]
  have time (c : Prop) : (∃ t, 9+t=(device x y).date ∧ c) ↔ c :=
    ⟨fun ⟨_,_,f⟩ => f,fun f => ⟨(device x y).date-9,by omega,f⟩⟩
  rw [time]
  cases y <;> simp <;> omega

end Rule30.Two.Feedback.Five.Rate
