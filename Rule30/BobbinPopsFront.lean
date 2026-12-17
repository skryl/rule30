import Rule30.BobbinPopsCycle

/-! Frontier of the binary tape. Each consumed high advances it by the appendant length. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

variable {w : Word} {t u : Nat} {s : State} {f : Stream} {i j h k m n : Nat}

def frontier (w : Word) (t : Nat) := t+(line source w t).length

def span (f : Stream) (n : Nat) := (children (block f n)).length

theorem span.tip (f : Stream) (k : Nat) :
    span f (k+1)=span f k+(birth (f k)).length := by
  simp [span,block.tip,children]

theorem span.bounds (f : Stream) (k : Nat) : k≤span f k ∧ span f k≤5*k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    have a := (show ∀ r : Digit,1≤(birth r).length ∧ (birth r).length≤5 by
      decide +kernel) (f k)
    rw [span.tip]
    omega

theorem frontier.phaseAt (w : Word) (t : Nat) :
    phase (frontier w t)=(read w t).write :=
  (scan.write _ _).symm

theorem scan.high (q : Digit) (x : Word) (e : (scan q x).ones≠[]) :
    ∃ m v,x=zeros m++true::v := by
  induction x generalizing q with
  | nil => exact False.elim (e rfl)
  | cons b x ih =>
    cases b with
    | false =>
      obtain ⟨m,v,h⟩ := ih (q+1) e
      exact ⟨m+1,v,by rw [h];rfl⟩
    | true => exact ⟨0,x,rfl⟩

theorem high (e : (read w t).ones.head?=some (f i)) :
    ∃ u,t<u ∧ read w u=pop (read w t) ∧
      frontier w u=frontier w t+(birth (f i)).length := by
  obtain ⟨m,v,h⟩ := scan.high (phase t) (line source w t)
    (show (read w t).ones≠[] by intro a;rw [a] at e;cases e)
  obtain ⟨a,b,c⟩ := advance h
  refine ⟨t+m+1,by omega,c,?_⟩
  rw [a] at e
  have d : phase (t+m)=f i := Option.some.inj e
  rw [frontier,frontier,b,d,h,List.length_append,List.length_append,List.length_cons,
    zeros,copies.length]
  change t+m+1+(v.length+(birth (f i)).length)=t+(1*m+(v.length+1))+(birth (f i)).length
  omega

theorem Streamed.command (g : Streamed (read w t) f k) :
    ∃ u,t+k≤u ∧ read w u=steps (read w t) k ∧
      frontier w u=frontier w t+span f k := by
  induction k with
  | zero => exact ⟨t,Nat.le_refl _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,a,b,c⟩ := ih (g.short (by omega))
    have d := g k (by omega)
    rw [←b] at d
    obtain ⟨v,l,e,z⟩ := high d
    refine ⟨v,by omega,?_,?_⟩
    · rw [e,b,steps]
    rw [z,c,span.tip,Nat.add_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
