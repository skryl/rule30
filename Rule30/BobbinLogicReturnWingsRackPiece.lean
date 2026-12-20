import Rule30.BobbinLogicReturnWingsRackWidth

/-! A word split into k pieces of period at most b retains such a
split after a fixed phase history. The period bound changes with the
duration, independently of the lengths of the individual pieces. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open Action (act below rep)
set_option Elab.async false

/-- Any initial portion of the periodic stream u u u ... -/
def Stream (u x : Tape) := ∃n,x <+: rep u n

/-- At most k periodic pieces, with periods bounded by b.
Empty pieces and fixed delimiters of length at most b are allowed. -/
def Pieces (b : Nat) : Nat → Tape → Prop
  | 0, x => x=[]
  | k+1, w => ∃u x z,u.length≤b ∧ Stream u x ∧ Pieces b k z ∧ w=x++z

namespace Pieces
variable {b n m k : Nat} {u v x y z w : Tape} {i : Digit}

theorem longer (u : Tape) (s : n ≤ m) : rep u n <+: rep u m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [rep.add]
  exact List.prefix_append _ _

theorem comparable (a : Stream u x) (c : Stream u y) : Aligned x y := by
  obtain ⟨n,l⟩ := a
  obtain ⟨m,r⟩ := c
  exact Aligned.both (l.trans (longer u (Nat.le_add_right n m)))
    (r.trans (longer u (Nat.le_add_left m n)))

private theorem rotate (i : Digit) (u : Tape) (n : Nat) :
    u ++ rep (i::u) n=rep (u ++ [i]) n ++ u := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,rep,List.append_assoc,List.append_assoc]
    simp only [List.cons_append,List.nil_append]
    rw [ih]

private theorem slide (q : Stream u (i::x)) : ∃v,v.length=u.length ∧ Stream v x := by
  obtain ⟨n,h⟩ := q
  cases u with
  | nil =>
    have t (k : Nat) : rep [] k=[] := by induction k <;> simp_all [rep]
    rw [t] at h
    have := h.length_le
    simp at this
  | cons d u =>
    cases n with
    | zero =>
      rw [rep] at h
      have := h.length_le
      simp at this
    | succ n =>
      rw [rep,List.cons_append,List.cons_prefix_cons,rotate] at h
      refine ⟨u ++ [d],by simp,n+1,?_⟩
      rw [rep.back,←List.append_assoc]
      exact h.2.trans (List.prefix_append _ _)

theorem tail (q : Pieces b k (i::x)) : Pieces b k x := by
  induction k with
  | zero => exact False.elim (List.noConfusion q)
  | succ k ih =>
    obtain ⟨u,y,z,l,a,c,e⟩ := q
    cases y with
    | nil =>
      rw [List.nil_append] at e
      subst z
      exact ⟨u,[],x,l,a,ih c,rfl⟩
    | cons j y =>
      obtain ⟨d,t,s⟩ := slide a
      rw [List.cons_append] at e
      exact ⟨d,y,z,t ▸ l,s,c,(List.cons.inj e).2⟩

theorem suffix (q : Pieces b k w) (s : x <:+ w) : Pieces b k x := by
  obtain ⟨y,rfl⟩ := s
  induction y with
  | nil => exact q
  | cons i y ih => exact ih (tail q)

def grow (h b : Nat) := 2^h*(5^h*b)

private theorem span (u : Tape) (n : Nat) : (rep u n).length=n*u.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep.back,List.length_append,ih,Nat.succ_mul]

theorem drive (a : Stream u x) (l : u.length≤b) (s : Tape) :
    ∃v,v.length≤grow s.length b ∧ Stream v (below x s) := by
  let t := rep u (5^s.length)
  have o : act t s=s := Action.order u s _ rfl
  obtain ⟨n,p⟩ := a
  have h := p.trans (longer u (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0<5)) :
      n≤5^s.length*n))
  rw [rep.mul] at h
  refine ⟨below t s,?_,n,?_⟩
  · have d : t.length ≤ 5^s.length*b := by
      rw [show t=rep u (5^s.length) from rfl,span]
      exact Nat.mul_le_mul_left _ l
    exact Nat.le_trans (Anchor.size _ _) (Nat.mul_le_mul_left _ d)
  have q := (Scale.copies ⟨o,rfl⟩ n).2
  rw [←q]
  obtain ⟨z,k⟩ := h
  change x ++ z=rep t n at k
  rw [←k,below.product]
  exact List.prefix_append _ _

theorem run (a : Pieces b k w) (s : Tape) : Pieces (grow s.length b) k (below w s) := by
  induction k generalizing w s with
  | zero =>
    rw [Pieces] at a
    subst w
    rw [Pieces]
    induction s with
    | nil => rfl
    | cons i s ih => exact ih
  | succ k ih =>
    obtain ⟨u,x,z,l,e,d,rfl⟩ := a
    obtain ⟨v,h,p⟩ := drive e l s
    have q := ih d (act x s)
    rw [Action.length] at q
    exact ⟨v,_,_,h,p,q,below.product _ _ _⟩

end Pieces
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
