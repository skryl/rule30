import Rule30.BobbinLogicTailCandidates

/-! Any choice of a common middle and terminal must allow both
groups of divider prefixes. Test the terminal backwards to infer
the passive history. The branch need not reuse the middle or issue
a predetermined number of extra copies. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
open Drift (Sends)
open Action (rep below)
open Ages (digit unitWord units)
open Ages.Fold (Same root image spell)
open Pulse.Lock (stable nextRow)
set_option Elab.async false
set_option maxRecDepth 18000

def seek (x : Tape) : Tape → Tape → Tape → Bool
  | [],y,t =>
    (Exact.sendFast 0 y).write==0 && !t.isEmpty && !decide (trap x y t)
  | q::r,y,t =>
    let p := q-(Exact.sendFast 0 t).write
    (Exact.sendFast 0 y).write==0 && seek x r (nextRow p y) (nextRow p t)

def permits (t : Tape) (g : Front) := seek g.2 g.1 [2] t
def accepts (t : Tape) := firstGroup.any (permits t) && secondGroup.any (permits t)

variable {x y t s h m : Tape}

theorem nonempty (g : below t h≠[]) : t≠[] := by
  intro e
  subst t
  exact g (Drift.Sends.empty h).2

theorem keeps (r : Tape) (d : Sends s x s unitWord)
    (a : Sends h y h (rep [2] 5)) (f : Action.act t h=r++(s++[3]))
    (g : below t h≠[]) : seek x r y t=true := by
  induction r generalizing h y t with
  | nil =>
    rw [List.nil_append] at f
    have z : ¬trap x y t := fun j => stalled j d a f
    have c : (send 0 y).write=0 := by
      cases h with
      | nil => have e := congrArg List.length f;simp [Action.length] at e
      | cons => exact (stable a).1
    have u : t.isEmpty=false := by simpa using nonempty g
    rw [seek,Exact.sendFast.eq,c,u,decide_eq_false z]
    rfl
  | cons q r ih =>
    cases h with
    | nil => contradiction
    | cons p h =>
      rw [Action.act,List.cons_append] at f
      obtain ⟨u,v⟩ := List.cons.inj f
      have e : q-(send 0 t).write=p := by
        rw [←u,Action.translate,show ∀i j : Digit,i+j-j=i by decide]
      have c : (send 0 y).write=0 := (stable a).1
      rw [seek,Exact.sendFast.eq,Exact.sendFast.eq,e,nextRow,nextRow,Exact.sendFast.eq,
          Exact.sendFast.eq,c,beq_self_eq_true,Bool.true_and]
      exact ih (stable a).2 v g

/-- Constraints on either data arm. The terminal can return any live
word. The outgoing middle is entirely free. -/
def Key (b : Bool) (m t : Tape) :=
  ∃s x h, Sends (3::s) (units (digit b)) x [] ∧ Sends x (units 5) x unitWord ∧
    Action.act m x=h ∧ Sends h [2] h (rep [2] 5) ∧
    Action.act t h=s++[3] ∧ below t h≠[]

theorem compact {b : Bool} (k : Key b m t) : Key b m (spell (root t) (image t)) := by
  obtain ⟨s,x,h,w,d,q,a,f,g⟩ := k
  have y : Same (spell (root t) (image t)) t := Ages.Fold.rewriteAs rfl
  refine ⟨s,x,h,w,d,q,a,(Normal.same y h).trans f,?_⟩
  cases h with
  | nil => have e := congrArg List.length f;simp [Action.length] at e
  | cons p h => rw [below,y.every];exact g

def keyDigit (b : Bool) : Digit := if b then 0 else 4

theorem usable {b : Bool} (k : Key b m t) :
    (keyDigit b+root m+root t=3 ∧ firstGroup.any (permits t)=true) ∨
    (keyDigit b+root m+root t=4 ∧ secondGroup.any (permits t)=true) := by
  obtain ⟨s,x,h,w,d,q,a,f,g⟩ := k
  have start : first (s++[3])=keyDigit b+root m+root t := by
    have e : (send 3 (units (digit b))).write=keyDigit b := by cases b <;> rfl
    rw [←f,←q,←w.1,Action.act,Action.act,Action.act,e,
      Action.translate m,Action.translate t]
    rfl
  have first' := entering (Pulse.head w d)
  obtain ⟨r,e,z,j,l⟩ := includes (n:=10) first'
  rw [j,List.append_assoc] at f start
  have p : permits t r=true := keeps r.1 l a f g
  rw [eight,List.mem_append] at e
  rcases e with u|u
  · exact Or.inl ⟨start.symm.trans (groupFirst r u _),List.any_eq_true.mpr ⟨r,u,p⟩⟩
  · exact Or.inr ⟨start.symm.trans (groupSecond r u _),List.any_eq_true.mpr ⟨r,u,p⟩⟩

theorem required (k : ∀b,Key b m t) : accepts t=true := by
  have a := usable (k false)
  have b := usable (k true)
  have j : ∀p q : Digit,keyDigit false+p+q≠keyDigit true+p+q := by decide
  rw [accepts,Bool.and_eq_true]
  rcases a with ⟨r,u⟩ | ⟨r,u⟩ <;> rcases b with ⟨f,v⟩ | ⟨f,v⟩
  · exact False.elim (j _ _ (r.trans f.symm))
  · exact ⟨u,v⟩
  · exact ⟨v,u⟩
  exact False.elim (j _ _ (r.trans f.symm))

theorem normalized (k : ∀b,Key b m t) : accepts (spell (root t) (image t))=true :=
  required fun b => compact (k b)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Clock
