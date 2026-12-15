import Rule30.ForwardLoomSieve

/-! A queue without E that contains G never reaches a mark or an
empty state. At least one true command is executed on every pass. -/
namespace Rule30.ForwardLoom.Sieve
open Token

def Safe (s : State) := ∀ i, ¬ Mark (At s i) ∧ ¬ CTS.halted (At s i)

theorem safe_back {s z : State} {n : Nat} (g : Walk s n z) (h : Safe z) : Safe s := by
  intro i
  by_cases l : i<n
  · exact ⟨g.2 i l,g.live (h 0).2 _ l⟩
  rw [show i=n+(i-n) by omega,plus,g.1]
  exact h _

theorem stream_add (xs ys : List Token) : stream (xs++ys)=stream xs++stream ys := by
  simp [stream,List.flatMap_append]

theorem stream_cons (a : Token) (xs : List Token) : stream (a::xs)=token a++stream xs := rfl

theorem stream_full (xs : List Token) (g : G∈xs) : 0<(stream xs).length := by
  cases xs with
  | nil => simp at g
  | cons x xs =>
    rw [stream_cons,List.length_append]
    exact Nat.add_pos_left (by cases x <;> decide) _

theorem unmarked (q : Phase) (hq : q.val%4=0) (x : Token) (h : x≠E) :
    let z := scan q (token x)
    z.alarm=false ∧ z.phase.val%4=0 ∧ E∉z.queue ∧ (x=G → G∈z.queue) := by
  revert hq q
  cases x <;> first | contradiction | decide +kernel

theorem preserve (q : Phase) (hq : q.val%4=0) (xs : List Token) (h : E∉xs) :
    ∃ j ys, Sweep q (stream xs) j (stream ys) ∧ j.val%4=0 ∧ E∉ys ∧ (G∈xs → G∈ys) := by
  induction xs generalizing q with
  | nil => exact ⟨q,[],idle _,hq,h,id⟩
  | cons x xs ih =>
    have k := unmarked q hq x (by intro e;apply h;rw [e];simp)
    obtain ⟨j,ys,s,u,v,f⟩ := ih _ k.2.1 (by intro g;exact h (List.mem_cons_of_mem _ g))
    refine ⟨j,(scan q (token x)).queue++ys,?_,u,?_,?_⟩
    · rw [stream_cons,stream_add]
      exact (check q (token x) k.1).join s
    · rw [List.mem_append,not_or]
      exact ⟨k.2.2.1,v⟩
    rw [List.mem_cons,List.mem_append]
    exact Or.imp (fun a => k.2.2.2 a.symm) f

theorem perpetual (q : Phase) (hq : q.val%4=0) (xs : List Token) (h : E∉xs)
    (g : G∈xs) : Safe (atPhase q (stream xs)) := by
  intro t
  induction t using Nat.strongRecOn generalizing q xs with
  | ind t ih =>
    obtain ⟨j,ys,s,u,v,f⟩ := preserve q hq xs h
    have a := s.pass
    have m := stream_full xs g
    have e := stream_full ys (f g)
    by_cases l : t<(stream xs).length
    · have y : (atPhase j (stream ys)).tape≠[] := List.ne_nil_of_length_pos e
      exact ⟨a.2 _ l,a.live y _ l⟩
    rw [show t=(stream xs).length+(t-(stream xs).length) by omega,plus,a.1]
    exact ih _ (by omega) _ u _ v (f g)

end Rule30.ForwardLoom.Sieve
