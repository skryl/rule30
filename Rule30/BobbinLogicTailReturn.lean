import Rule30.BobbinLogicTailEscape

/-! A terminal with four emitted highs would have to survive the
escape test on the second group of prefixes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
open Drift (Sends)
open Action (rep)
open Ages (unitWord)
open Ages.Fold (spell image root)
open Pulse.Lock (stable)
set_option Elab.async false
set_option maxRecDepth 50000

/-- Advance the passive unit and terminal through the prefix. The
earlier filter checks the cursor conditions and non-extinction. -/
def leaves (x : Tape) : Tape → Tape → Tape → Bool
  | [],y,t => !decide (sink x y t)
  | q::r,y,t =>
    let p := q-(Exact.sendFast 0 t).write
    leaves x r (Pulse.Lock.nextRow p y) (Pulse.Lock.nextRow p t)

def viable (t : Tape) (g : Front) := permits t g && leaves g.2 g.1 [2] t
def checked (t : Tape) := accepts t && secondGroup.any (viable t)

variable {x y t m s h : Tape}

theorem escapes (r : Tape) (d : Sends s x s unitWord)
    (a : Sends h y h (rep [2] 5)) (f : Action.act t h=r++(s++[3])) :
    leaves x r y t=true := by
  induction r generalizing h y t with
  | nil =>
    rw [List.nil_append] at f
    have z : ¬sink x y t := fun j => fails j d a f
    rw [leaves,decide_eq_false z];rfl
  | cons q r ih =>
    cases h with
    | nil => contradiction
    | cons p h =>
      rw [Action.act,List.cons_append] at f
      obtain ⟨u,v⟩ := List.cons.inj f
      have e : q-(send 0 t).write=p := by
        rw [←u,Action.translate,show ∀i j : Digit,i+j-j=i by decide]
      rw [leaves,Exact.sendFast.eq,e,Pulse.Lock.nextRow,Pulse.Lock.nextRow,
        Exact.sendFast.eq,Exact.sendFast.eq]
      exact ih (stable a).2 v

theorem usable' {b : Bool} (k : Key b m t) :
    keyDigit b+root m+root t=3 ∨ secondGroup.any (viable t)=true := by
  obtain ⟨s,x,h,w,d,q,a,f,g⟩ := k
  have start : first (s++[3])=keyDigit b+root m+root t := by
    have e : (send 3 (Ages.units (Ages.digit b))).write=keyDigit b := by cases b <;> rfl
    rw [←f,←q,←w.1,Action.act,Action.act,Action.act,e,
      Action.translate m,Action.translate t]
    rfl
  obtain ⟨r,e,z,j,l⟩ := includes (n:=10) (entering (Pulse.head w d))
  rw [j,List.append_assoc] at f start
  rw [eight,List.mem_append] at e
  rcases e with u|u
  · exact Or.inl (start.symm.trans (groupFirst r u _))
  · right
    refine List.any_eq_true.mpr ⟨r,u,?_⟩
    unfold viable permits
    rw [keeps r.1 l a f g,escapes r.1 l a f]
    rfl

theorem necessary (k : ∀b,Key b m t) : checked (spell (root t) (image t))=true := by
  rw [checked,normalized k,Bool.true_and]
  rcases usable' (compact (k false)) with u|u
  · rcases usable' (compact (k true)) with h|h
    · exact False.elim ((show ∀p q : Digit,keyDigit false+p+q≠keyDigit true+p+q
        by decide) _ _ (u.trans h.symm))
    exact h
  exact u

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock.Escape
