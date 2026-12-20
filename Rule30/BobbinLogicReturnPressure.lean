import Rule30.BobbinLogicReturnCallsAgesDirectPrism

/-! The first two inlet phases of a divider are coupled across data
values, regardless of how the program after the data was compiled.
Adding one more unit permutes these phase pairs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure
open Action (rep)
open Ages.Fold (root)
open Tail.Pulse (profile reduce emit many)
set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Mark := Digit × Digit

/-- Add `i` to the first inlet when normalizing the mass profile of
the repeated unit. The next inlet uses the literal second sweep. -/
def mark (i p : Digit) (front program : Tape) : Mark :=
  let f := send p front
  (f.write+i,(send (send f.write program).write f.ones).write)

def more (x : State) (m : Mark) : Mark :=
  (m.1+x.write,m.2+x.write+root (emit x m.1))

def advance (x : State) (m : Mark) : Nat → Mark
  | 0 => m
  | n+1 => more x (advance x m n)

/-- Any number of five-copy blocks of the population can sit between
the data residue and the controller. The inlet at the second sweep
still uses the first sweep's actual final cursor. -/
theorem inlet (i p : Digit) (front program u : Tape) (n : Nat) :
    (mark i p front program).2 =
      (send (send p (front++rep u (5*n)++program)).write
        (send p front).ones).write := by
  have h : ∀q, (send q (rep u (5*n))).write=q := by
    induction n with
    | zero => intro q; rfl
    | succ n ih =>
      intro q
      rw [Nat.mul_succ,rep.add,send.append,ih]
      have f : root (rep u 5)=0 := congrArg State.write (Ages.Fold.Prism.five u)
      change (send q (rep u 5)).write=q
      rw [Action.translate]
      exact (show ∀a b : Digit,b=0 → a+b=a by decide) _ _ f
  rw [mark,send.append,send.append]
  change _=(send (send (send (send p front).write (rep u (5*n))).write program).write _).write
  rw [h]

/-- The unknown front and program are identical on both branches.
Their effect cancels when we compare the two inlet pairs. -/
theorem extend (i p : Digit) (front program u : Tape) :
    mark i p (front++u) program =
      more (reduce (profile u) i) (mark i p front program) := by
  simp only [mark,send.append,pre,more,Tail.Pulse.cancel]
  apply Prod.ext
  · change (send (send p front).write u).write+i=_
    rw [Action.translate]
    exact (show ∀a b c : Digit,a+b+c=a+c+b by decide)
      (send p front).write (profile u).write i
  change (send (send (send (send (send p front).write u).write program).write
      (send p front).ones).write (send (send p front).write u).ones).write=_
  have jump (v : Tape) (q : Digit) : (send q v).write=q+root v := Action.translate v q
  rw [Tail.Pulse.emitted u]
  simp only [jump]
  exact (show ∀a b c d e : Digit,a+b+c+d+e=a+c+d+b+e by decide)
    (p+root front) (profile u).write (root program) (root (send p front).ones)
    (root (emit (profile u) (p+root front)))

theorem compare (i p : Digit) (front program u : Tape) (n k : Nat) :
    mark i p (front++rep u (n+k)) program =
      advance (reduce (profile u) i) (mark i p (front++rep u n) program) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,rep.back,←List.append_assoc,extend,ih,advance]

/-- The reported phase pairs on different data inputs are always in
the same orbit of `more`, independent of the size of either word. -/
theorem necessary (i p : Digit) (front program u : Tape) (a b : Nat)
    (allowed : Mark → Prop) (g : a<b) (l : b≤4)
    (x : allowed (mark i p (front++rep u a) program))
    (y : allowed (mark i p (front++rep u b) program)) :
    ∃m k, 1≤k ∧ k≤4 ∧ allowed m ∧ allowed (advance (reduce (profile u) i) m k) := by
  refine ⟨_,b-a,by omega,by omega,x,?_⟩
  rw [←compare,show a+(b-a)=b by omega]
  exact y

local instance : Std.Associative (α:=Digit) (·+·) := ⟨by decide⟩
local instance : Std.Commutative (α:=Digit) (·+·) := ⟨by decide⟩

private def count (a q : Digit) (z : Tape) :=
  let c := fun x => root (Normal.move x z)
  c a + c (a+q) + c (a+q+q) + c (a+q+q+q) + c (a+q+q+q+q)

private theorem counts (a q : Digit) (z w : Tape) :
    count a q (z++w)=count a q z + count a q w := by
  have add (v u : Tape) : root (v++u)=root v+root u := by
    rw [root,send.append]
    exact Action.translate u _
  simp only [count,Normal.move,List.map_append,add]
  ac_rfl

private theorem total {a q : Digit} {z : Tape} (r : q≠0) (l : z.length=5) :
    count a q z=0 := by
  have unit : ∀a q j : Digit,q≠0 → count a q [j]=1 := by decide
  obtain ⟨x,y,w,v,t,h⟩ : ∃x y w v t,z=[x,y,w,v,t] := by
    cases z with | nil => simp at l | cons x z =>
      cases z with | nil => simp at l | cons y z =>
        cases z with | nil => simp at l | cons w z =>
          cases z with | nil => simp at l | cons v z =>
            cases z with | nil => simp at l | cons t z =>
              simp only [List.length_cons] at l
              have h : z=[] := List.length_eq_zero_iff.mp (by omega)
              exact ⟨x,y,w,v,t,by rw [h]⟩
  subst z
  change count a q ([x]++([y]++([w]++([v]++[t]))))=0
  simp only [counts,unit a q _ r]
  rfl

/-- Five readings of any shifted mass-five profile return the marker.
Every emitted digit visits the exceptional letter 3 exactly once. -/
theorem period (x : State) (m : Mark) (r : x.write≠0) (l : x.ones.length=5) :
    advance x m 5=m := by
  obtain ⟨q,z⟩ := x
  obtain ⟨a,b⟩ := m
  have e : advance ⟨q,z⟩ (a,b) 5 =
      (a+(q+q+q+q+q),b+(q+q+q+q+q)+count a q z) := by
    simp only [advance,more,emit,count]
    apply Prod.ext <;> simp only <;> ac_rfl
  rw [e,total (q:=q) r l,show ∀i : Digit,i+i+i+i+i=0 by decide]
  simp

theorem residue (i p : Digit) (front program u : Tape) (n : Nat)
    (r : (profile u).write≠0) (l : (profile u).ones.length=5) :
    mark i p (front++rep u n) program =
      mark i p (front++rep u (n%5)) program := by
  have h (k : Nat) :
      mark i p (front++rep u (n%5+5*k)) program =
        mark i p (front++rep u (n%5)) program := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,compare,period (reduce (profile u) i) _ r,ih]
      simp [reduce,Normal.move,l]
  have d := h (n/5)
  rw [Nat.mod_add_div] at d
  exact d

/-- Test the two markers without guessing an initial cursor, header,
control word, or either population. For a finite set of admissible
markers this checks four displacements for each element. -/
def pair (x : State) (allowed : Mark → Prop) :=
  ∃m k, 1≤k ∧ k≤4 ∧ allowed m ∧ allowed (advance x m k)

theorem branch (i p : Digit) (front program u : Tape) (n m : Nat)
    (r : (profile u).write≠0) (l : (profile u).ones.length=5)
    (allowed : Mark → Prop) (g : n%5≠m%5)
    (v : allowed (mark i p (front++rep u n) program))
    (w : allowed (mark i p (front++rep u m) program)) :
    pair (reduce (profile u) i) allowed := by
  rw [residue _ _ _ _ _ _ r l] at v w
  rcases Nat.lt_or_gt_of_ne g with h|h
  · exact necessary i p front program u _ _ allowed h (by omega) v w
  exact necessary i p front program u _ _ allowed h (by omega) w v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pressure
