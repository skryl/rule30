import Rule30.BobbinLogicTailPrimeEpochMemoryCode
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-!
A complete clock acts by a triangular permutation on every finite raw
prefix. The first return time doubles or stays fixed when we add a
cell. This section also proves that the period exactly classifies the
epochs stored on that prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

variable {s t : Tape} {n p i j k : Nat}

def Same (n : Nat) (s t : Tape) := ∀r<n,s r=t r

theorem Same.symm (h : Same n s t) : Same n t s := fun r l => (h r l).symm

theorem Same.trans {u : Tape} (h : Same n s t) (g : Same n t u) : Same n s u :=
  fun r l => (h r l).trans (g r l)

theorem Same.cut (h : Same (n+1) s t) : Same n s t := fun r l => h r (by omega)

theorem compose (i k : Nat) (s : Tape) : age (i+k) s=age i (age k s) := by
  rw [age,append_train,fill_append]
  rfl

theorem Same.later (h : Same n s t) (i : Nat) : Same n (age i s) (age i t) :=
  fillLocalMany h _

theorem earlier (h : Same n (age i s) (age i t)) : Same n s t := by
  have z := Zero.Cycle.undo h (Twin.train clock.reverse [] i)
  rwa [age,age,Repeat.unpacked,Repeat.unpacked] at z

structure Period (s : Tape) (n p : Nat) : Prop where
  pos : 0<p
  cycle : Same n (age p s) s
  early : ∀k,0<k → k<p → ¬Same n (age k s) s

theorem Period.next (h : Period s n p) : Period s (n+1) p ∨ Period s (n+1) (p+p) := by
  by_cases e : Same (n+1) (age p s) s
  · exact Or.inl ⟨h.pos,e,fun k b c v => h.early k b c v.cut⟩
  right
  refine ⟨by have := h.pos;omega,?_,?_⟩
  · rw [compose]
    exact Machine.Fixed.doubling _ h.cycle
  intro k b c f
  by_cases a : k<p
  · exact h.early k b a f.cut
  by_cases u : k=p
  · exact e (u ▸ f)
  have l := (h.cycle.later (k-p))
  rw [←compose,Nat.sub_add_cancel (by omega : p≤k)] at l
  exact h.early (k-p) (by omega) (by omega) (l.symm.trans f.cut)

theorem Period.reduce (h : Period s n p) (i : Nat) :
    Same n (age i s) (age (i%p) s) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i<p
    · rw [Nat.mod_eq_of_lt a]
      exact fun _ _ => rfl
    have b := h.cycle.later (i-p)
    rw [←compose,Nat.sub_add_cancel (by omega : p≤i)] at b
    rw [Nat.mod_eq_sub_mod (by omega : i≥p)]
    exact b.trans (ih _ (by have := h.pos;omega))

theorem Period.different (h : Period s n p) (l : i<j) (v : j<p)
    (a : Same n (age i s) (age j s)) : False := by
  rw [show j=i+(j-i) by omega,compose] at a
  exact h.early (j-i) (by omega) (by omega) (earlier a.symm)

theorem Period.same (h : Period s n p) :
    Same n (age i s) (age j s) ↔ i%p=j%p := by
  constructor
  · intro f
    have g := (h.reduce i).symm.trans (f.trans (h.reduce j))
    have u := Nat.mod_lt i h.pos
    have v := Nat.mod_lt j h.pos
    have b : ¬i%p<j%p := fun l => h.different l v g
    have a : ¬j%p<i%p := fun l => h.different l u g.symm
    omega
  intro f
  have g := h.reduce i
  rw [f] at g
  exact g.trans (h.reduce j).symm

theorem periods (s : Tape) (n : Nat) :
    ∃j≤n, Period s n (2^j) ∧ ∀k≤j,∃m≤n,Period s m (2^k) := by
  induction n with
  | zero =>
    have e : Period s 0 (2^0) := ⟨by decide,by intro i hi;omega,by intro k b c;simp at c;omega⟩
    refine ⟨0,by omega,e,?_⟩
    intro k hk
    rw [show k=0 by omega]
    exact ⟨0,by omega,e⟩
  | succ n ih =>
    obtain ⟨j,h,p,g⟩ := ih
    rcases p.next with a|a
    · refine ⟨j,by omega,a,?_⟩
      intro k hk
      obtain ⟨m,l,q⟩ := g k hk
      exact ⟨m,by omega,q⟩
    rw [←Nat.mul_two,←Nat.pow_succ] at a
    refine ⟨j+1,by omega,a,?_⟩
    intro k hk
    by_cases v : k=j+1
    · rw [v]; exact ⟨n+1,by omega,a⟩
    obtain ⟨m,l,q⟩ := g k (by omega)
    exact ⟨m,by omega,q⟩

end Field.Pair.Prime.Epoch.Half.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
