import Rule30.BobbinLogicQuadratic
import Rule30.BobbinLogicCrossing

/-! An eventual quadratic lower bound for every prefix of a direct
recording of one nonhalting two-counter instance. The counted cost
is the number of real high heads between the initial and the final
milestone, separate from the number of intervening zero commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

variable {P : Word} {x : CTS.Config (Shape.table P)}
  {w : Word} {f : Nat → Layout} {clock : Nat → Nat} {pool : List Layout}

theorem Recording.subinterval (h : Recording x w f clock)
    {t m n : Nat} (l : t+m≤n) : expense w clock t m≤expense w clock 0 n := by
  have a := h.add (Nat.le_add_right t m)
  have b := h.add (Nat.zero_le n)
  have c := h.mono (Nat.zero_le t)
  have d := h.mono l
  unfold expense
  rw [Nat.zero_add]
  omega

/-- The first pass crossing the threshold floor(n / D) finishes
by command n. Its large sweep therefore charges the prefix too. -/
theorem Recording.prefixBound (h : Recording x w f clock) (p : P≠[])
    (formats : ∀i,f i∈pool) {D k₀ : Nat} (pos : 0<D)
    (reach : ∀k,k₀<k → LargeSweep P x k (D*k))
    (n : Nat)
    (size : (k₀+1+2*(8*((block P pool.length+1)*(P.length+1))))*D≤n) :
    n*n≤((4*D)*(4*D)*coefficient P pool.length)*expense w clock 0 n := by
  let k := n/D
  have large := (Nat.le_div_iff_mul_le pos).mpr size
  change k₀+1+2*(8*((block P pool.length+1)*(P.length+1)))≤k at large
  obtain ⟨t,u,atStart,finish,wide,heavy⟩ := reach k (by omega)
  have a := h.lower p formats t u atStart (by omega) heavy
  have b := h.subinterval (Nat.le_trans finish (Nat.mul_div_le n D))
  have c : n≤4*D*u.length := by
    have e : n<(k+1)*D := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have g := Nat.mul_le_mul_right D (show k+1≤4*u.length by omega)
    rw [Nat.mul_right_comm] at g
    omega
  apply Nat.le_trans (Nat.mul_le_mul c c)
  rw [Nat.mul_mul_mul_comm, Nat.mul_assoc ((4*D)*(4*D))]
  exact Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.mul_le_mul_left _ b))

theorem Recording.global (h : Recording x w f clock) (p : P≠[]) (live : Paced P x) :
    ∃A N,0<A ∧ ∀n,N≤n →
      n*n≤A*expense w clock 0 n ∧ n*n≤A*(clock n-clock 0) := by
  obtain ⟨pool,formats⟩ := h.finite
  obtain ⟨D,pos,k₀,reach⟩ := live
  let A := (4*D)*(4*D)*coefficient P pool.length
  refine ⟨A,(k₀+1+2*(8*((block P pool.length+1)*(P.length+1))))*D,?_,?_⟩
  · unfold A coefficient block
    repeat' first | apply Nat.mul_pos | omega
  intro n l
  have a := h.prefixBound p formats pos reach n l
  have b : expense w clock 0 n≤clock n-clock 0 := by
    rw [expense,Nat.zero_add]
    exact paid.le ..
  exact ⟨a,Nat.le_trans a (Nat.mul_le_mul_left _ b)⟩

/-- No direct recording of a single nonhalting Fixed CM2 trajectory
has subquadratic total high-pop cost. All tape formats and dates
may depend on this instance. -/
theorem cmGlobal (p : Two.CM.Table) (s : Two.CM.State) (live : ¬Two.CM.Terminates p s)
    (h : Recording (P:=Fixed.P) (input p s) w f clock) :
    ∃A N,0<A ∧ ∀n,N≤n →
      n*n≤A*expense w clock 0 n ∧ n*n≤A*(clock n-clock 0) := by
  apply h.global Fixed.nonempty
  exact pacedFixed (Two.CM.program p) (Two.CM.start p s)
    (fun a => live ((Two.CM.partialRun p s).mp ((Two.CM.correct p s).mp a)))

theorem loopGlobal (y : Nat)
    (h : Recording (P:=Fixed.P) (input Two.CM.example3 ⟨0,0,y⟩) w f clock) :
    ∃A N,0<A ∧ ∀n,N≤n →
      n*n≤A*expense w clock 0 n ∧ n*n≤A*(clock n-clock 0) :=
  cmGlobal _ _ (fun a => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 y).mp a)) h

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
