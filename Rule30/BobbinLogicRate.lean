import Rule30.BobbinLogicHeavy
import Rule30.BobbinLogicCapacityWord

/-! The rate obstruction follows an individual source trajectory.
Every one-step correspondence may choose its own format and how
many ordered high pops separate these two milestones. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {P : Word} {x : CTS.Config (Shape.table P)}
  {pool : List Layout} {f : Nat → Layout} {K : Nat}

def shown (x : CTS.Config (Shape.table P)) (f : Nat → Layout) (i : Nat) :=
  ((f i).load (iterateSource CTS.next x i).tape).ones

def Rate (x : CTS.Config (Shape.table P)) (f : Nat → Layout) (K : Nat) :=
  ∀i,∃k,k≤K ∧ Shift (shown x f i) (shown x f (i+1)) k

theorem Rate.interval (h : Rate x f K) (i n : Nat) :
    ∃k,k≤K*n ∧ Shift (shown x f i) (shown x f (i+n)) k := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,Shift.refl _⟩
  | succ n ih =>
    obtain ⟨a,g,r⟩ := ih
    obtain ⟨b,l,s⟩ := h (i+n)
    exact ⟨a+b,by rw [Nat.mul_succ];omega,r.trans s⟩

theorem Rate.sparse (h : Rate x f K) (faithful : ∀i,(f i).distinct) (p : P≠[])
    (t : Nat) (b : Bool) (u : Word)
    (atStart : iterateSource CTS.next x t=state P (b::u) []) :
    Sparse P u (K*8) (fun i => f (t+8*(i+1))) := by
  intro a v w split room same
  let j := t+8*(a.length+1)
  have launch : iterateSource CTS.next x j=state P (v++w) (batch P (b::a)) := by
    rw [show j=t+8*(b::a).length by rfl,Code.plus,atStart,split,List.append_assoc,
      ←List.cons_append,segment,List.nil_append]
  obtain ⟨k,g,q⟩ := h.interval j (8*v.length)
  have e : f j=f (j+8*v.length) := by
    dsimp only at same
    rw [show j+8*v.length=t+8*(a.length+v.length+1) by unfold j;omega]
    exact same
  rw [shown,shown,Code.plus _ j,launch,segment,←e] at q
  rw [←Nat.mul_assoc] at g
  exact charge (f j) P v w (batch P (b::a)) k (faithful j) (marked P _ p (by simp))
    (Nat.le_trans g room) q

/-- A quantitative bound for *every* phase-four visit. Excess above
three times the number of letters must be paid for by the number of
available formats or the maximum pop cost per source command. -/
theorem Rate.mass (h : Rate x f K) (p : P≠[])
    (formats : ∀i,f i∈pool) (faithful : ∀i,(f i).distinct)
    (t : Nat) (u : Word) (atStart : iterateSource CTS.next x t=state P u []) :
    weight P u≤3*u.length+(allowance P pool.length (K*8)+(P.length+1)) := by
  cases u with
  | nil => exact Nat.zero_le _
  | cons b u =>
    have g := total pool _ _ _ _ (fun i _ => formats (t+8*(i+1)))
      (h.sparse faithful p t b u atStart)
    have l := light P b
    rw [List.length_cons,show b::u=[b]++u from rfl,weight_add]
    omega

theorem Heavy.noRate (a : Heavy P x) (p : P≠[])
    (formats : ∀i,f i∈pool) (faithful : ∀i,(f i).distinct) (K : Nat) :
    ¬Rate x f K := by
  intro h
  obtain ⟨t,u,e,z⟩ := a (allowance P pool.length (K*8)+(P.length+1))
  exact Nat.not_lt_of_ge (h.mass p formats faithful t u e) z

private theorem prior (k : Nat → Nat) (m : Nat) : ∃n,∀i,i<m → k i≤n := by
  induction m with
  | zero => exact ⟨0,by intros;omega⟩
  | succ m ih =>
    obtain ⟨n,r⟩ := ih
    refine ⟨n+k m,?_⟩
    intro i h
    by_cases l : i=m
    · subst i;omega
    have := r i (by omega)
    omega

/-- In any literal trace on an expanding source, arbitrarily late
individual source commands cost arbitrarily many high pops. -/
theorem Heavy.unbounded (a : Heavy P x) (p : P≠[])
    (formats : ∀i,f i∈pool) (faithful : ∀i,(f i).distinct)
    (k : Nat → Nat) (hits : ∀i,Shift (shown x f i) (shown x f (i+1)) (k i))
    (m B : Nat) : ∃i,m≤i ∧ B<k i := by
  obtain ⟨n,r⟩ := prior k m
  apply Classical.byContradiction
  intro no
  apply a.noRate p formats faithful (n+B)
  intro i
  refine ⟨k i,?_,hits i⟩
  by_cases h : i<m
  · have := r i h;omega
  have v : k i≤B := Nat.le_of_not_gt (fun b => no ⟨i,by omega,b⟩)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
