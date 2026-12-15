import Rule30.ForwardKnockMotion

/-!
Only the OR of the two front origin flags is required by the
alarm. The next flag has a unique date in either kind of motion.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardBounce (Desk)
open ForwardRhythm (Edge Read Hit Signal Trip outbound)
open ForwardLocal (now)
open ForwardBeat (first)

def pass (a : Nat) (x v : Int) (s : Nat) := x+v*((s:Int)-a)

def First (r t : Nat) (f g : Nat → Int) :=
  r<t ∧ (f t=0 ∨ g t=0) ∧ ∀ s, r≤s → s<t → f s≠0 ∧ g s≠0

variable {d r t u : Nat} {i : Int} {b : Bool} {x : Desk} {z : Edge} {e : Hit}
  {f g : Nat → Int}

theorem First.unique (a : First r t f g) (c : First r u f g) : t=u := by
  by_cases h : t<u
  · have := c.2.2 t (Nat.le_of_lt a.1) h
    rcases a.2.1 with k|k <;> omega
  by_cases h : u<t
  · have := a.2.2 u (Nat.le_of_lt c.1) h
    rcases c.2.1 with k|k <;> omega
  omega

theorem Follow.first (q : Trip d z 0 2 (outbound b) (now d x) u)
    (h : Follow d z x i b u t) (k : Signal d z 1 r) :
    ∃ a y m, Signal d z 0 a ∧
      y=2*↑(a-now d x)+outbound b*↑(r-a) ∧ m=i+multiple x*y ∧
      First r t (pass r y 2) (pass r m (multiple x*2)) := by
  obtain ⟨a,_,_,_,p,v,_,_,j,l,c,n,o,_⟩ := h
  obtain ⟨_,_,_,y,p',v',_,_,c',n',o'⟩ := q
  obtain rfl := k.unique v
  obtain rfl := k.unique v'
  obtain rfl := p.unique p'
  have s := (linear o).2
  have e' := (linear o').2
  refine ⟨a,y,_,p,?_,?_,j,Or.inr s,?_⟩
  · rw [n'.exact,c'.exact,Int.zero_add]
  · rw [n.exact,c.exact,n'.exact,c'.exact,Int.zero_add,Int.mul_add,←Int.mul_assoc,
      ←Int.mul_assoc,Int.add_assoc]
  intro m _ v
  unfold pass
  unfold multiple at s ⊢
  split at s <;> rename_i eq
  · rw [if_pos eq]
    omega
  rw [if_neg eq]
  omega

theorem reading (q : Read d x i e) (l : now d e.port.pose<r) (u : r<first d e) :
    First r (first d e) (pass (now d e.port.pose) i (-1)) (pass (now d e.port.pose) 0 8) := by
  obtain ⟨_,_,v,_⟩ := q
  have h := (linear v.1).2
  unfold first at *
  refine ⟨u,Or.inl ?_,?_⟩
  · unfold pass;omega
  intro s j k
  unfold pass;omega

end Rule30.ForwardKnock
