import Rule30.CompassGrowthCounterDelayGuard

/-!
The first n guards pass. The next physical suffix check distinguishes
two rows with identical PC, balances and newly written gate bit.
The alternative wait exceeds the entire ordinary reload bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay

variable {k : Nat} {p : Program k} {c : State k} {u v : Window} {j : Int}

theorem Shadow.long (a : Shadow u v j) (h : Regular p c u)
    (l : j<ray k u) (b : ray k (follow p u)≤j) :
    accepts p (post v)=false ∧
      pulse k (post v).width (total (Two.step p c))<jump p (post v) ∧
      256*(post u).width<jump p (post v) := by
  have d : accepts p (post v)=false :=
    Bool.eq_false_iff.mpr fun z => by have := (a.guard h l).mp z;omega
  have g := a.same h l
  have e := (a.equal h l).1
  have t := (duration p (post_ready g) (Two.step p c)).1
  rw [jump,if_neg (by rw [d];decide),travel,g.step.2.2.2.1]
  refine ⟨d,t,Nat.lt_trans ?_ t⟩
  let m := total (Two.step p c)
  let w := (post u).width
  have l0 : 16≤w := h.phase.2
  have q : 4≤level k m := by unfold level;omega
  have i := Nat.lt_two_pow_self (n:=w-5)
  have r := Nat.pow_le_pow_right (show 0<2 by decide)
    (show (w-5)+9≤w+level k m by omega)
  rw [Nat.pow_add,show 2^9=512 by decide] at r
  rw [e,pulse]
  change 256*w<2^(w+level k m)
  omega

theorem Shadow.until (a : Shadow u v j) (h : Regular p c u) {n : Nat}
    (l : j<ray k (state p u n)) (i : Nat) (f : i≤n) :
    elapsed p v i=elapsed p u i ∧
      Shadow (state p u i) (state p v i) j := by
  induction i with
  | zero => exact ⟨rfl,a⟩
  | succ i ih =>
    have r0 := h.deeper (Nat.zero_le n)
    rw [show state p u 0=u from rfl] at r0
    have d := a.same h (Int.lt_of_lt_of_le l r0)
    obtain ⟨z,r⟩ := ih (by omega)
    have e : j<ray k (follow p (state p u i)) := by
      have b := h.deeper f
      rw [state,Stop.successor] at b
      exact Int.lt_of_lt_of_le l b
    obtain ⟨t,y⟩ := r.next (h.always i) e
    refine ⟨?_,?_⟩
    · rw [←(schedule d i).2,←(schedule h.holds i).2,t,z]
    rw [state,Stop.successor,state,Stop.successor]
    exact y

variable (p c) (n : Nat)

def other := flip (seed p c n) (tap p c n)

theorem shadow : Shadow (seed p c n) (other p c n) (tap p c n) :=
  changed (started p c n) (interior p c n).1 (interior p c n).2

theorem under (e : Even k) {i : Nat} (b : i≤n) :
    tap p c n<ray k (state p (seed p c n) i) := by
  rw [addressed p c e n]
  have := (started p c n).deeper b
  omega

theorem alternative (e : Even k) : Holds p c (other p c n) := by
  have g := under p c n e (Nat.zero_le n)
  rw [show state p (seed p c n) 0=seed p c n from rfl] at g
  exact (shadow p c n).same (started p c n) g

theorem before (e : Even k) (i : Nat) (b : i≤n) :
    let u := state p (seed p c n) i
    let v := state p (other p c n) i
    elapsed p (other p c n) i=elapsed p (seed p c n) i ∧
      v.width=u.width ∧ bit p (post v)=bit p (post u) ∧
      relay p (post v)=relay p (post u) ∧
      Rightmost v.data u.data (tap p c n) ∧
      (accepts p (post v)=true ↔ i<n) := by
  have h := started p c n
  have f := h.always i
  have l := under p c n e b
  obtain ⟨t,a⟩ := (shadow p c n).until h (under p c n e (Nat.le_refl _)) i b
  obtain ⟨_,d,q,_⟩ := a.equal f l
  refine ⟨t,a.width,d,q,a.diff,?_⟩
  rw [a.guard f l]
  constructor
  · intro r
    by_cases w : i<n
    · exact w
    have y := f.cut.2
    have g := addressed p c e n
    have j : i=n := by omega
    subst i
    omega
  intro z
  have x := under p c n e z
  rw [state,Stop.successor] at x
  exact x

theorem delayed (e : Even k) :
    let u := state p (seed p c n) n
    let v := state p (other p c n) n
    accepts p (post u)=true ∧ accepts p (post v)=false ∧
      jump p (post u)<256*(post u).width ∧ 256*(post u).width<jump p (post v) ∧
      elapsed p (seed p c n) (n+1)<elapsed p (other p c n) (n+1) := by
  have h := started p c n
  have g := h.always n
  have f := under p c n e (Nat.le_refl _)
  obtain ⟨r,a⟩ := (shadow p c n).until h f n (Nat.le_refl _)
  obtain ⟨x,_,y⟩ := a.long g f (by rw [addressed p c e n];have := g.cut.2;omega)
  refine ⟨g.posted.2.2.1,x,g.short,y,?_⟩
  rw [←(schedule h.holds n).2,←(schedule (alternative p c n e) n).2,r,cost,cost]
  have := g.short
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
