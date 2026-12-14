import Rule30.NorCause

/-!
Any number of distinct right-moving command addresses can be used
in sequence. Each receives a NOR result, performs an arbitrarily
large finite number of sensitive reads, and alternates command
values between those reads. A diagnostic choice at each writer's
output affects every designated sensitive read there and cannot
reach any later address in the sequence.
-/
namespace Rule30.NorSweep
open Counter Pulse Writeback BlockReturn

theorem Gate.agree {x y : Row} {j : Int} {c a : Bool} (g : Gate y j c a)
    (e : Above (j-1) x y) : Gate x j c a :=
  ⟨(e _ (by omega)).trans g.high,(e _ (by omega)).trans g.op,(e _ (by omega)).trans g.data⟩

/-- At tick t a writer has just replaced 1 by 0. Its result can
optionally be changed for the causal test. The actual trajectory is
obtained by taking z=false at every writer. -/
structure Slot (n gap : Nat) where
  j : Int
  t : Nat
  pos : 0 < t
  early : Nat → Nat
  late : Nat → Nat
  wait : t+gap ≤ early 0
  first : ∀ k ≤ n, early 0 ≤ early k
  before : ∀ k ≤ n, early k < late k
  ordered : ∀ k l, k < l → l ≤ n → late k < early l
  writer : Gate (cell one (t-1)) (j+1) true false
  write : cell one t j = false
  read : ∀ z k, k ≤ n →
    Gate (cell (put (cell one t) j z) (early k-t)) j z false
  alternate : ∀ k ≤ n, ∃ a, Gate (cell one (late k)) j true a

namespace Slot
variable {n gap : Nat} (p : Slot n gap)

theorem exists_below (n gap : Nat) (bound : Int) :
    ∃ p : Slot n gap, p.j+2 ≤ bound := by
  obtain ⟨f,q,big,far⟩ := coverage 0 n (-bound).toNat gap
  obtain ⟨t,lo,hi,written,bit,reader⟩ := q.reuse (by omega) (by omega)
  have start (k : Nat) (hk : k ≤ n) : q.early 0 ≤ q.early k :=
    (q.return_early (Nat.zero_le _) hk).order
  refine ⟨⟨q.loc,t,by omega,q.early,q.late,by omega,start,fun k _ => q.order_pair k,
    fun _ _ lt le => q.order_next lt le,written,bit,?_,fun k le => ⟨_,q.second_gate k le⟩⟩,?_⟩
  · intro z k le
    cases z with
    | true =>
      have e := (reader k le).2.2.1
      rwa [changed,bit,Bool.not_false] at e
    | false =>
      have := start k le
      have eq : put (cell one t) q.loc false = cell one t := by
        funext i
        by_cases h : i=q.loc
        · rw [h,put,if_pos rfl,bit]
        exact if_neg h
      rw [eq,← step_rows,Nat.add_sub_of_le (by omega)]
      exact (reader k le).1
  have h : f.parity ≤ 1 := by rw [← f.aligned 0];omega
  change q.loc+2 ≤ bound
  unfold Schedule.loc Family.site address
  omega

/-- A row changed arbitrarily to the left by all preceding slots
still has the correct writer, all sensitive reads, and the entire
future right context for the remaining slots. -/
theorem works {x : Row} (agree : Above (p.j-1) x (cell one (p.t-1))) (z : Bool) :
    let y := put (cell x 1) p.j z
    Gate x (p.j+1) true false ∧ cell x 1 p.j = false ∧
    (∀ k ≤ n, Gate (cell y (p.early k-p.t)) p.j z false ∧
      cell y (p.early k-p.t+1) (p.j-1) = !z) ∧
    (∀ u ≥ p.t, Above (p.j+1) (cell y (u-p.t)) (cell one u)) := by
  intro y
  have pos := p.pos
  have next := agree.after 1
  rw [← step_rows,Nat.sub_add_cancel pos] at next
  refine ⟨p.writer.agree (fun i hi => agree _ (by omega)),(next _ (by omega)).trans p.write,?_,?_⟩
  · intro k le
    have high : Above (p.j-1) y (put (cell one p.t) p.j z) := by
      intro i hi
      simp only [y,put,next i hi]
    have gate := (p.read z k le).agree (high.after _)
    exact ⟨gate,by rw [step_rows,gate.result];simp [nor]⟩
  intro u hu
  have high : Above (p.j+1) y (cell one p.t) := by
    intro i hi
    rw [show y i = cell x 1 i from if_neg (by omega),next _ (by omega)]
  have e := high.after (u-p.t)
  rwa [← step_rows,Nat.add_sub_of_le hu] at e

/-- A whole episode can be delayed together, keeping the same
address and the same relative observation times. -/
theorem postpone (lower : Nat) : ∃ q : Slot n gap, q.j=p.j ∧ lower < q.t := by
  let m := (1-p.j).toNat+lower
  let d := delay 0 m
  have dl : lower < d := Nat.lt_of_le_of_lt (show lower ≤ 0+m by unfold m;omega)
    Nat.lt_two_pow_self
  have blank : Blank one (0:Nat) := fun i hi => decide_eq_false (by omega)
  have high (t : Nat) : Above (p.j-1) (cell one (t+d)) (cell one t) :=
    fun i hi => periodic blank _ m _ (by unfold m;omega)
  have pos := p.pos
  have first := p.wait
  refine ⟨⟨p.j,p.t+d,by omega,fun k => p.early k+d,fun k => p.late k+d,by dsimp;omega,
    fun k le => Nat.add_le_add_right (p.first k le) _,
    fun k le => Nat.add_lt_add_right (p.before k le) _,
    fun k l lt le => Nat.add_lt_add_right (p.ordered k l lt le) _,?_,?_,?_,?_⟩,
    rfl,by dsimp;omega⟩
  · rw [show p.t+d-1=p.t-1+d by omega]
    exact p.writer.agree (fun _ h => high _ _ (by omega))
  · rw [high p.t _ (by omega),p.write]
  · intro z k le
    have e : Above (p.j-1) (put (cell one (p.t+d)) p.j z) (put (cell one p.t) p.j z) :=
      fun i hi => by simp only [put,high p.t i hi]
    rw [show p.early k+d-(p.t+d)=p.early k-p.t by omega]
    exact (p.read _ _ le).agree (e.after _)
  intro k le
  obtain ⟨a,g⟩ := p.alternate k le
  exact ⟨a,g.agree (high _)⟩

end Slot

/-- A time-ordered list of m slots, with the last slot outermost.
The previous writer's influence can reach only sites strictly below
the next gate's three-cell interface. -/
def Batch (n gap : Nat) : Nat → Int → Nat → Prop
  | 0, _, _ => True
  | m+1, bound, finish => ∃ p : Slot n gap,
      p.j+2 ≤ bound ∧ p.late n+1 ≤ finish ∧ Batch n gap m p.j (p.t-1)

theorem banks (n gap m : Nat) (bound : Int) : ∃ finish, Batch n gap m bound finish := by
  induction m generalizing bound with
  | zero => exact ⟨0,True.intro⟩
  | succ m ih =>
    obtain ⟨p,below⟩ := Slot.exists_below n gap bound
    obtain ⟨u,h⟩ := ih p.j
    obtain ⟨q,same,after⟩ := p.postpone u
    refine ⟨q.late n+1,q,by omega,Nat.le_refl _,?_⟩
    rw [same]
    cases m with
    | zero => trivial
    | succ m =>
      obtain ⟨r,lo,hi,rest⟩ := h
      exact ⟨r,lo,by omega,rest⟩

end Rule30.NorSweep
