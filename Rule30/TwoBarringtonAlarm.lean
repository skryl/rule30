import Rule30.TwoBarrington
import Rule30.TwoFeedbackFiveAlarm

/-!
An all-tick stationary answer. A leading query bit selects the
requested Boolean value. The same displacement, periodic exteriors
and sole possible alarm time work for either polarity and all input
assignments. Each command consumes exactly 39 physical ticks.
-/
namespace Rule30.Two.Barrington
open Feedback Feedback.Five
open Pulse.Five (Formula)
variable {α : Type}

def commands (f : Formula α) (v : α → Bool) (wanted : Bool) :=
  wanted :: (compile f .a false).map (read v)

def count (f : Formula α) := (compile f .a false).length+1
def span (f : Formula α) := turns (count f)+delay (count f)
def deadline (f : Formula α) := date (count f)
def install (f : Formula α) (v : α → Bool) (wanted : Bool) := board (commands f v wanted) 2

theorem count_eq (f : Formula α) (v : α → Bool) (wanted : Bool) :
    (commands f v wanted).length=count f := by simp [commands,count]

theorem evaluate (f : Formula α) (v : α → Bool) (wanted : Bool) :
    eval (commands f v wanted) 2=0 ↔ f.eval v=wanted := by
  change runPins v (compile f .a false) (act wanted 2)=0 ↔ _
  rw [correct,Bool.xor_false]
  cases wanted <;> cases f.eval v <;> decide

theorem pulse (f : Formula α) (v : α → Bool) (wanted : Bool) (t : Nat) :
    detector.fires (run (install f v wanted) t) ↔ t=deadline f ∧ f.eval v=wanted := by
  rw [install,Five.pulse,count_eq,evaluate];rfl

theorem eventually (f : Formula α) (v : α → Bool) (wanted : Bool) :
    detector.eventually (install f v wanted) ↔ f.eval v=wanted := by
  rw [install,Five.eventually,evaluate]

theorem fast (f : Formula α) :
    count f≤10*4^f.depth+1 ∧ count f+2≤13*4^rank f ∧
    deadline f=13*((3*count f+106)*2049)+4 := by
  have h := depth_cost f .a false
  have e := cost f .a false
  simp only [Bool.toNat_false] at h
  unfold deadline date delay turns count
  omega

def encoding (f : Formula α) (v : List Bool → α → Bool) (wanted : Bool) :=
  patch Parity.period (fun _ => -66*↑(span f)) (fun _ => 72*span f+8)
    (fun w => install f (v w) wanted)

theorem geometry (f : Formula α) (v : List Bool → α → Bool) (wanted : Bool) (w : List Bool) :
    (encoding f v wanted).start w= -66*↑(span f) ∧
      ((encoding f v wanted).data w).length=72*span f+8 := by
  simp only [encoding,patch,List.length_ofFn,and_self]

theorem encoded (f : Formula α) (v : List Bool → α → Bool) (wanted : Bool) (w : List Bool) :
    (encoding f v wanted).row w=install f (v w) wanted := by
  apply patched
  · intro i hi
    let n := span f
    let j := (-66*(n:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      have h : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact h ⟨_,Nat.mod_lt j Parity.period.positive⟩
    let cs := commands f (v w) wanted
    have u := exterior cs (delay (count f))
    rw [show cs.length=count f from count_eq _ _ _] at u
    change i< -66*n at hi
    change Parity.period.read j=board cs 2 i
    rw [board,placed,Wall.place,show cs.length=count f from count_eq _ _ _,e,Five.seed,
      if_pos (by unfold n span at *;omega),u _ (by unfold n span at *;omega),Wall.stripe]
    unfold j n span at *
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change -66*↑(span f)+↑(72*span f+8:Nat)≤i at hi
    unfold span at hi
    rw [install,board,placed,Wall.place,count_eq,Five.seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Two.Barrington
