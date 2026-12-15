import Rule30.ForwardWitnessShort

/-!
After a one the pilot can execute both write trips. If it starts
at the witness, its zero test is a physical meeting plus the
pilot's finite remainder. The witness stays strictly positive.
-/
namespace Rule30.ForwardWitness
open ForwardLocal (Steps Home)

def anchor (m : Mode) (w : Int) := a (turn m) w

def back (m : Mode) (w x : Int) :=
  pilot x=(if m=.free then site w else 0) ∧ x%512=0

theorem park (m : Mode) {w : Int} (l : 0<w) : b (turn m) w=w ∧ 0<site w := by
  cases m <;> simp [b,turn,site] <;> omega

theorem back_iff (m : Mode) {w : Int} (h : whole w) (x : Int) :
    back m w (anchor m w+x) ↔ x=0 := by
  unfold whole at h
  cases m <;> simp [back,anchor,turn,a,pilot,site] <;> omega

inductive HomeAt (m : Mode) (w v : Int) : Nat → Int → Nat → Prop
  | stop {x t} : back m w x → HomeAt m w v t x t
  | tick {x t u} : ¬back m w x → HomeAt m w v (t+1) (x+v) u → HomeAt m w v t x u

variable {v w x y : Int} {m : Mode} {t u r : Nat}

theorem HomeAt.unique (h : HomeAt m w v t x u) (g : HomeAt m w v t x r) : u=r := by
  induction h generalizing r with
  | stop h => cases g with
    | stop => rfl
    | tick k _ => exact False.elim (k h)
  | tick h _ ih => cases g with
    | stop k => exact False.elim (h k)
    | tick _ g => exact ih g

theorem writeSteps (h : Steps v x t y) (m : Mode) (w : Int) :
    Steps v (anchor m w+x) t (anchor m w+y) := by
  induction h with
  | stop => exact .stop
  | tick _ ih =>
    apply Steps.tick
    rw [Int.add_assoc]
    exact ih

theorem writeHome (h : Home v t x u) (m : Mode) (e : whole w) :
    HomeAt m w v t (anchor m w+x) u := by
  induction h with
  | stop => exact .stop ((back_iff m e 0).mpr rfl)
  | tick h _ ih =>
    refine .tick (fun v => h ((back_iff m e _).mp v)) ?_
    rw [Int.add_assoc]
    exact ih

end Rule30.ForwardWitness
