import Rule30.BobbinLogicInterval

/-! A quadratic lower bound in the number of source commands on
arbitrarily long intervals of a single compiled orbit. The constant
depends on the source payload and the number of formats. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

private theorem arithmetic (n a M T k : Nat) (pos : 0<M)
    (size : 8*((T+1)*M)≤n) (hard : 7*n<2*a)
    (ledger : ∀R,R*a≤R*(3*n+(R+T+1)*M)+k*(T*M)) :
    n*n≤64*M*(T*M)*k := by
  let R := n/(8*M)
  have h : 8*M≤n := by rw [Nat.succ_mul T M] at size;omega
  have live : 0<R := Nat.div_pos h (by omega)
  have small : 8*(R*M)≤n := by
    rw [Nat.mul_comm R M,←Nat.mul_assoc];exact Nat.mul_div_le _ _
  have large : n≤16*M*R := by
    have e : 8*M*R+n%(8*M)=n := Nat.div_add_mod _ _
    have u := Nat.mod_lt n (show 0<8*M by omega)
    have g := Nat.le_mul_of_pos_right (8*M) live
    rw [Nat.mul_assoc] at e g ⊢
    omega
  have err : 4*((R+T+1)*M)≤n := by
    rw [Nat.add_assoc R T 1,Nat.add_mul]
    omega
  have p := Nat.mul_le_mul_left R (Nat.le_of_lt hard)
  have b := Nat.mul_le_mul_left R err
  have q := ledger R
  rw [Nat.mul_left_comm R 7,Nat.mul_left_comm R 2] at p
  rw [Nat.mul_left_comm R 4] at b
  rw [Nat.mul_add R,Nat.mul_left_comm R 3] at q
  have charge : R*n≤4*(k*(T*M)) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right n large)
  rw [Nat.mul_assoc (16*M)]
  apply Nat.le_trans (Nat.mul_le_mul_left (16*M) charge)
  rw [Nat.mul_comm k (T*M),←Nat.mul_assoc (16*M),Nat.mul_right_comm 16 M 4,
    show 16*4=64 by decide,←Nat.mul_assoc]
  exact Nat.le_refl _

def coefficient (P : Word) (C : Nat) :=
  64*(P.length+1)*(block P C*(P.length+1))

variable {P : Word} {x : CTS.Config (Shape.table P)}
  {w : Word} {f : Nat → Layout} {clock : Nat → Nat} {pool : List Layout}

/-- For a sufficiently long heavy sweep, all the high pops during
these 8N commands together cost at least N² divided by a constant. -/
theorem Recording.lower (h : Recording x w f clock) (p : P≠[])
    (formats : ∀i,f i∈pool) (t : Nat) (u : Word)
    (atStart : iterateSource CTS.next x t=state P u [])
    (size : 8*((block P pool.length+1)*(P.length+1))≤u.length)
    (hard : 7*u.length<2*weight P u) :
    u.length*u.length ≤ coefficient P pool.length * expense w clock t (8*u.length) :=
  arithmetic _ _ _ _ _ (Nat.succ_pos _) size hard (h.costBound p formats t u atStart)

private theorem past (x : CTS.Config (Shape.table P)) (t : Nat) :
    ∃r,∀j,j<t → (iterateSource CTS.next x j).tape.length≤r := by
  induction t with
  | zero => exact ⟨0,by intros;omega⟩
  | succ t ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨r+(iterateSource CTS.next x t).tape.length,?_⟩
    intro j e
    by_cases b : j=t
    · subst j;omega
    have := h j (by omega)
    omega

theorem Rich.late (h : Rich P x) (start N : Nat) :
    ∃t u,start≤t ∧ N≤u.length ∧ iterateSource CTS.next x t=state P u [] ∧
      7*u.length<2*weight P u := by
  obtain ⟨r,z⟩ := past x start
  obtain ⟨t,u,e,l⟩ := h ((N+r)*(P.length+1))
  have big : N+r<u.length := by
    apply Nat.lt_of_not_ge
    intro small
    have := Nat.le_trans (cheap P u) (Nat.mul_le_mul_right (P.length+1) small)
    omega
  refine ⟨t,u,?_,by omega,e,by omega⟩
  apply Nat.le_of_not_gt
  intro early
  have b := z _ early
  rw [e,state,Burst.field,List.append_nil] at b
  change (Weave.input u).length≤r at b
  rw [Weave.length] at b
  omega

/-- One fixed coefficient works on arbitrarily long and arbitrarily
late intervals of this very same recording. -/
theorem Recording.quadratic (h : Recording x w f clock) (p : P≠[]) (live : Rich P x)
    (formats : ∀i,f i∈pool) (start N : Nat) :
    ∃t u,start≤t ∧ N≤u.length ∧ iterateSource CTS.next x t=state P u [] ∧
      u.length*u.length ≤ coefficient P pool.length * expense w clock t (8*u.length) := by
  obtain ⟨t,u,d,l,e,r⟩ := live.late start (N+8*((block P pool.length+1)*(P.length+1)))
  exact ⟨t,u,d,by omega,e,h.lower p formats t u e (by omega) r⟩

theorem cmQuadratic (p : Two.CM.Table) (s : Two.CM.State) (live : ¬Two.CM.Terminates p s)
    (h : Recording (P:=Fixed.P) (input p s) w f clock) :
    ∃D,∀start N : Nat,∃t n,start≤t ∧ N≤n ∧
      n*n≤D*expense w clock t (8*n) ∧ n*n≤D*(clock (t+8*n)-clock t) := by
  obtain ⟨pool,formats⟩ := h.finite
  have dense : Rich Fixed.P (input p s) :=
    richFixed (Two.CM.program p) (Two.CM.start p s)
      (fun a => live ((Two.CM.partialRun p s).mp ((Two.CM.correct p s).mp a)))
  refine ⟨coefficient Fixed.P pool.length,?_⟩
  intro start N
  obtain ⟨t,u,d,l,_,r⟩ := h.quadratic Fixed.nonempty dense formats start N
  exact ⟨t,u.length,d,l,r,Nat.le_trans r (Nat.mul_le_mul_left _ (paid.le ..))⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
