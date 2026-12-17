import Rule30.ClockPipelineRun

/-!
A single position in the initial row supplies the input. The
eight-cell alarm uses the same positions on all rows and on all
programs. At each intermediate date the current row holds the
input to the remaining program.
-/
namespace Rule30.ClockPipeline
open Ruler (frame)
open ClockAlarm (Rings Hit First seam deadline place install)
open Quad.Glider.Courier (Below)

def seed (cs : Program) (b : Bool) :=
  install (prepared cs b) 0 (duration cs)

def input (cs : Program) := address cs-place 0 (duration cs)
def site (as bs : Program) := address bs+↑(duration as)-place 0 (duration (as++bs))

variable {as bs cs : Program} {b : Bool} {x : Row}

theorem aligned (cs : Program) : duration cs%12=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [duration];have := c.reset;omega

theorem safe (cs : Program) : 0≤address cs := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons c cs ih => rw [address,Stage.pin];omega

theorem time_add (as bs : Program) : duration (as++bs)=duration as+duration bs := by
  induction as with
  | nil => simp [duration]
  | cons c as ih => rw [List.cons_append,duration,duration,ih,Nat.add_assoc]

theorem Valid.boundary (v : Valid (as++bs) b) (h : Ready x (as++bs) b) :
    Ready (frame x (duration as)) bs (output as b) ∧ Valid bs (output as b) := by
  induction as generalizing x b with
  | nil => rw [duration,Ruler.origin];exact ⟨h,v⟩
  | cons c as ih =>
    rw [List.cons_append] at v h
    rw [duration,Ruler.add,output]
    exact ih v.2 (h.next v.1)

theorem terminal (v : Valid cs b) :
    ClockAlarm.Train (frame (prepared cs b) (duration cs)) 0 (output cs b) :=
  ((initialized cs b).finish v).train

theorem alarm (v : Valid cs b) : Rings (seed cs b) ↔ output cs b=false :=
  ClockAlarm.detects (terminal v) rfl (aligned cs)

theorem precise (v : Valid cs b) :
    (output cs b=false → First (seed cs b) (deadline (duration cs))) ∧
    (output cs b=true → ∀ t, ¬Hit (run (seed cs b) t) 0) :=
  ClockAlarm.valid_result (terminal v) rfl (aligned cs)

theorem live (v : Valid (as++bs) b) :
    run (seed (as++bs) b) (duration as) (site as bs)=output as b := by
  have l := safe bs
  rw [seed,site,ClockAlarm.intact _ _ _ _ _ (by unfold seam;omega)]
  exact (v.boundary (initialized _ _)).1.pin

theorem right (cs : Program) (b : Bool) (i : Int) (h : input cs≤i) :
    seed cs b i=(Forward.state b).testBit (i-input cs).toNat := by
  have l := safe cs
  unfold input at *
  rw [seed,install,ClockAlarm.shift,ClockAlarm.wall_high _ _ _ _ (by unfold seam;omega),
      prepared,if_neg (by omega),
      show i+place 0 (duration cs)-address cs=i-(address cs-place 0 (duration cs)) by omega]

theorem left (cs : Program) (b : Bool) (i : Int) (h : i< -6*↑(deadline (duration cs))) :
    seed cs b i=decide (i%2=0) := ClockAlarm.west _ _ _ _ h

theorem single (cs : Program) (i : Int) :
    seed cs false i ≠ seed cs true i ↔ i=input cs := by
  by_cases l : input cs≤i
  · rw [right _ _ _ l,right _ _ _ l,show Forward.state true=Forward.state false ^^^ 2^0 by decide,
      Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=input cs
    · subst i; simp
    simp [show (0:Nat)≠(i-input cs).toNat by omega,e]
  have z : i≠input cs := by omega
  unfold input at l
  by_cases lo : i+place 0 (duration cs)<seam 0 (duration cs)
  · unfold seed install ClockAlarm.shift ClockAlarm.wall Quad.Glider.Courier.paste
    rw [if_pos lo,if_pos lo]; simp [z]
  unfold seed install ClockAlarm.shift
  rw [ClockAlarm.wall_high _ _ _ _ (by omega),ClockAlarm.wall_high _ _ _ _ (by omega),
    prepared,prepared,if_pos (by omega),if_pos (by omega)]
  simp [z]

end Rule30.ClockPipeline
