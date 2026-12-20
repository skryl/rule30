import Rule30.BobbinLogicReturnCallsAgesDirectPrismGuard

/-! Infer the first eleven phases at a live middle from the eight
possible initial divider prefixes. Both arms must work with a common
middle and terminal. Their outputs may be arbitrary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Front
open Tail.Clock (firstGroup secondGroup first keyDigit)
open Tail.Pulse.Lock (nextRow)
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 30000

abbrev Entry := Tape × Tape

def lift (b : Bool) (g : Entry) : Entry :=
  let x := act (units (digit b)) (3::g.1)
  (x,below (units 5) x)

def inspect (x : Tape) : Tape → Tape → Tape → Bool
  | [],m,y => !m.isEmpty && (Exact.sendFast 0 y).write==0 && !decide (Guard.trap x m y)
  | p::s,m,y =>
    let z := Exact.sendFast p m
    (Exact.sendFast 0 y).write==0 && inspect x s z.ones (nextRow z.write y)

def allows (q : Digit) (w : Tape) (g : Entry) : Bool :=
  match g.1 with
  | [] => false
  | p::s => inspect g.2 s (Normal.move p w) (nextRow (p+q) [2])

def live (b : Bool) (m t : Tape) :=
  ∃s x h, Sends (3::s) (units (digit b)) x [] ∧ Sends x (units 5) x unitWord ∧
    act m x=h ∧ Sends h [2] h (rep [2] 5) ∧ act t h=s++[3] ∧ below m x≠[]

variable {x y t s m u : Tape} {b : Bool}

theorem pass (r : Tape) (d : Sends s x s unitWord)
    (a : Sends (act m (r++s)) y (act m (r++s)) (rep [2] 5))
    (e : below m (r++s)≠[]) : inspect x r m y=true := by
  induction r generalizing y m with
  | nil =>
    rw [List.nil_append] at a e
    have k : (send 0 y).write=0 := by
      cases s with
      | nil =>
        have z : y=rep [2] 5 := a.2
        rw [z];rfl
      | cons p s => exact (Tail.Pulse.Lock.stable a).1
    have f : m.isEmpty=false := by simpa using Tail.Clock.nonempty e
    have v : ¬Guard.trap x m y := fun j => Guard.misses j d a
    rw [inspect,Exact.sendFast.eq,f,k,decide_eq_false v]
    rfl
  | cons p r ih =>
    rw [List.cons_append,act] at a
    have k : (send 0 y).write=0 := (Tail.Pulse.Lock.stable a).1
    rw [inspect,Exact.sendFast.eq,Exact.sendFast.eq,k,beq_self_eq_true,Bool.true_and,
      nextRow,Exact.sendFast.eq]
    exact ih (Tail.Pulse.Lock.stable a).2 e

theorem passFirst {p : Digit} (r : Tape) (d : Sends s x s unitWord)
    (a : Sends (act m (p::(r++s))) [2] (act m (p::(r++s))) (rep [2] 5))
    (e : below m (p::(r++s))≠[]) : allows (root m) (image m) (p::r,x)=true := by
  rw [act,translate] at a
  rw [below,translate] at e
  simp only [allows,nextRow,Exact.sendFast.eq]
  exact pass r d (Tail.Pulse.Lock.stable a).2 e

theorem branches (j : live b m t) :
    (keyDigit b+root m+root t=3 ∧
      (firstGroup.map (lift b)).any (allows (root m) (image m))=true) ∨
    (keyDigit b+root m+root t=4 ∧
      (secondGroup.map (lift b)).any (allows (root m) (image m))=true) := by
  obtain ⟨s,x,h,w,d,q,a,f,g⟩ := j
  have start : Tail.Clock.first (s++[3])=keyDigit b+root m+root t := by
    have e : (send 3 (units (digit b))).write=keyDigit b := by cases b <;> rfl
    rw [←f,←q,←w.1,act,act,act,e,Action.translate m,Action.translate t]
    rfl
  obtain ⟨r,k,z,e,_⟩ := Tail.Clock.includes (n:=10)
    (Tail.Clock.entering (Tail.Pulse.head w d))
  rw [e,List.append_assoc] at start
  have v : allows (root m) (image m) (lift b r)=true := by
    rw [←q,←w.1,e,←List.cons_append,Action.extend] at a
    rw [←w.1,e,←List.cons_append,Action.extend] at d g
    exact passFirst _ (Tail.Pulse.remainder d) a g
  rw [Tail.Clock.eight,List.mem_append] at k
  rcases k with k|k
  · exact Or.inl ⟨start.symm.trans (Tail.Clock.groupFirst r k _),
      List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨r,k,rfl⟩,v⟩⟩
  exact Or.inr ⟨start.symm.trans (Tail.Clock.groupSecond r k _),
    List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨r,k,rfl⟩,v⟩⟩

def left := firstGroup.map (lift false)
def right := secondGroup.map (lift true)

def accepts (q : Digit) (w : Tape) :=
  left.any (allows q w) && right.any (allows q w)

theorem required (h : ∀b,live b m t) :
    root m + root t=4 ∧ accepts (root m) (image m)=true := by
  have a := branches (h false)
  have b := branches (h true)
  have c : ∀i j : Digit,
      (keyDigit false+i+j=3 ∨ keyDigit false+i+j=4) →
      (keyDigit true+i+j=3 ∨ keyDigit true+i+j=4) →
      i+j=4 ∧ keyDigit false+i+j≠4 ∧ keyDigit true+i+j≠3 := by decide
  obtain ⟨r,p,q⟩ := c (root m) (root t) (a.imp And.left And.left) (b.imp And.left And.left)
  have u := a.resolve_right (fun e => p e.1)
  have v := b.resolve_left (fun e => q e.1)
  rw [accepts,Bool.and_eq_true]
  exact ⟨r,u.2,v.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Front
