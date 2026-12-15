import Rule30.CompassGrowthCounterDelay

/-!
When all available levels are even, the active power increases
by exactly two per instruction. This makes the future geometric
addresses available without simulating the source machine.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
open Scale.Fresh (single)
open HeadContact (Train)

def Even (k : Nat) := ∀ m, level k m%2=0

theorem even {k : Nat} (a : k.log2+1≤4 ∨ (k.log2+1)%2=0) : Even k := by
  intro m
  unfold level
  omega

variable {k : Nat} {p : Program k} {c : State k} {u : Window}

theorem Regular.parity (h : Regular p c u) (a : Even k) : power u%2=1 := by
  obtain ⟨w,e⟩ := h.canonical
  have f : u.width=(reference p w c).bound := e.trans (measured_at p w c).2.symm
  rw [power,f,(index p w c).1]
  have := a (total c)
  omega

theorem Regular.growth (h : Regular p c u) :
    power u<power (follow p u) ∧ power (follow p u)≤power u+2 := by
  let m := total (Two.step p c)
  have f : (follow p u).width=(reference p (post u).width (Two.step p c)).bound :=
    h.forward.trans (measured_at p _ _).2.symm
  have b := h.phase.1
  have l := h.result.2.1
  have e : level k m≤level k (total c)+2 := gain p c
  have r : power (follow p u)=2*offset k (post u).width m+level k m+1 := by
    rw [power,f]
    exact (index p _ _).1
  unfold offset at r
  omega

theorem Regular.constant (h : Regular p c u) (a : Even k) (n : Nat) :
    power (state p u n)=power u+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := h.always n
    have b := g.growth
    have d := g.parity a
    have f := g.next.parity a
    rw [state,Stop.successor]
    change power (follow p (state p u n))=_
    omega

theorem Regular.address (h : Regular p c u) :
    ray k u=single.train.ray (power u-1) := by
  obtain ⟨i,e,f⟩ := h.result.1
  rw [ray,power,e,Nat.add_sub_cancel]
  exact f

theorem Regular.deeper (h : Regular p c u) {i n : Nat} (l : i≤n) :
    ray k (state p u n)≤ray k (state p u i) := by
  induction n with
  | zero => rw [show i=0 by omega];exact Int.le_refl _
  | succ n ih =>
    by_cases a : i=n+1
    · rw [a];exact Int.le_refl _
    have g := (h.always n).cut.2
    rw [state,Stop.successor]
    exact Int.le_trans (Int.le_of_lt g) (ih (by omega))

variable (p c)

def seed (n : Nat) := reference p (2^(4*n)) c

def tap (n : Nat) := single.train.ray (power (seed p c n)-1+2*n)-1

theorem started (n : Nat) : Regular p c (seed p c n) := regular p c _

theorem addressed (a : Even k) (n : Nat) :
    tap p c n=ray k (state p (seed p c n) n)-1 := by
  have g := started p c n
  have e := g.result.2.1
  rw [tap,(g.always n).address,g.constant a]
  rw [show power (seed p c n)+2*n-1=power (seed p c n)-1+2*n by omega]

theorem interior (n : Nat) :
    -(↑(seed p c n).width:Int)<tap p c n ∧ tap p c n<0 := by
  let u := seed p c n
  let i := power u-1+2*n
  have a : n+1≤power u := by
    let w := 2^(4*n)
    have f : u.width=(reference p w c).bound := (measured_at p w c).1
    have t : 4*n≤w.log2 := (Nat.le_log2 (show w≠0 by exact Nat.ne_of_gt (Nat.two_pow_pos _))).mpr
      (Nat.le_refl _)
    rw [power,f,(index p w c).1]
    have := (index p w c).2.2
    omega
  have t : single.train.spacing i=2^i := by
    change 2^(-(0:Int)).toNat*2^i=_
    simp
  have b := (single.train.bounds i).2
  rw [t] at b
  have e : 2^(4*power u+1)≤u.width := (started p c n).result.2.2.1
  have g : 2^(i+2)≤2^(4*power u+1) :=
    Nat.pow_le_pow_right (by decide) (by unfold i;omega)
  rw [Nat.pow_succ _ (i+1),Nat.pow_succ _ i] at g
  change -(u.width:Int)<0-↑(single.train.distance i)-1 ∧ (0:Int)-↑(single.train.distance i)-1<0
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast.Delay
