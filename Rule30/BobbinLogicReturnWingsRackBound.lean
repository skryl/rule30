import Rule30.BobbinLogicReturnWingsRackCap

/-! Move to a nonempty command within a bounded number of false
branches. Thus the obstruction is independent of the current
command and of the widths of other rows in the proposed family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift.Pieces
open HiddenTile.Ivy.Fifo (table)
set_option Elab.async false

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop}

private theorem reach (p : CTS.Program) (t v : Nat) :
    ∃ j,j≤2*p.size ∧ table p (t+j)=table p v := by
  let i := t%p.size
  let k := v%p.size
  have a : i<p.size := Nat.mod_lt _ p.positive
  have b : k<p.size := Nat.mod_lt _ p.positive
  refine ⟨p.size-i+k,by omega,?_⟩
  apply congrArg p.rules
  apply Fin.ext
  change (t+(p.size-i+k))%p.size=k
  rw [Nat.add_mod,Nat.add_mod_mod,show t%p.size=i from rfl,
    show i+(p.size-i+k)=p.size+k by omega,Nat.add_mod_left,Nat.mod_eq_of_lt b]

private theorem caps (h : Orbit p R) (k b j : Nat) :
    ∃N,∀i,i≤j → Cap p R k (passes i b) N := by
  induction j with
  | zero =>
    obtain ⟨N,q⟩ := activeCap h k (passes 0 b)
    exact ⟨N,fun i l => by rw [show i=0 by omega];exact q⟩
  | succ j ih =>
    obtain ⟨N,q⟩ := ih
    obtain ⟨M,w⟩ := activeCap h k (passes (j+1) b)
    refine ⟨N+M,?_⟩
    intro i l t n g e a c
    by_cases s : i≤j
    · have := q i s t n g e a c
      omega
    rw [show i=j+1 by omega] at c
    have := w t n g e a c
    omega

/-- Uniform width bound for the 32-sweep equations with a terminal
made of k periodic pieces, each of period at most b. Other controls
are completely unrestricted. -/
theorem widthCap (h : Orbit p R) (a : ∃v,table p v≠[]) (k b : Nat) :
    ∃N,∀t n g,R t (n+3) g → Pieces b k (g (n+2)) → n+3≤N := by
  obtain ⟨v,d⟩ := a
  obtain ⟨N,r⟩ := caps h k b (2*p.size)
  refine ⟨N+2*p.size+3,?_⟩
  intro t m g e q
  obtain ⟨j,l,u⟩ := reach p t v
  by_cases s : j≤m
  · obtain ⟨n,z⟩ := Nat.exists_eq_add_of_le s
    rw [Nat.add_comm] at z
    subst m
    obtain ⟨f,y,w⟩ := skip h j e q
    have c := r j l _ _ _ y (by simp [u,add,fresh,d]) w
    omega
  omega

theorem escape (h : Orbit p R) (a : ∃v,table p v≠[])
    (unbounded : ∀N,∃t n g,R t (n+3) g ∧ N<n+3) (k b : Nat) :
    ∃t n g,R t (n+3) g ∧ ¬ Pieces b k (g (n+2)) := by
  obtain ⟨N,u⟩ := widthCap h a k b
  obtain ⟨t,n,g,e,l⟩ := unbounded N
  exact ⟨t,n,g,e,fun q => Nat.not_le_of_gt l (u _ _ _ e q)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift.Pieces
