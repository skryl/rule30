import Rule30.ForwardLoomHistoryReference

/-! No two different visits have compatible right ends, even
when we compare only the shorter of their two terminal windows. -/
namespace Rule30.SparseTag.History.Visit
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)

structure Overlap (v w : Visit) : Prop where
  right : v.edge=w.edge
  common : ∀ i,cut v.size≤i → cut w.size≤i → v.ray i=w.ray i

variable {v w : Visit}

theorem Overlap.symm (h : Overlap v w) : Overlap w v :=
  ⟨h.right.symm,fun _ a b => (h.common _ b a).symm⟩

theorem Overlap.digits (h : Overlap v w) (k : Nat)
    (a : k≤Duel.address v.size) (b : k≤Duel.address w.size) :
    key v.size v.m%2^k=key w.size w.m%2^k := by
  have q : v.epoch%2^k=w.epoch%2^k := by
    apply (seed program).sameResidue
    intro i hi
    have g := (seed program).decreasing (by omega : k<Duel.address v.size+1)
    have d := (seed program).decreasing (by omega : k<Duel.address w.size+1)
    exact h.common _ (by unfold cut;omega) (by unfold cut;omega)
  have e := h.right
  rw [v.position,w.position] at e
  let base (x : Visit) := (seed program).P*Sync.template x.size x.b
  have r : (v.epoch+key v.size v.m+(base w+Sync.ticks w.size))%2^k=
      (w.epoch+key w.size w.m+(base v+Sync.ticks v.size))%2^k := by
    apply congrArg (·%2^k)
    dsimp only [epoch,base]
    omega
  have l : 2^k ∣ base v+Sync.ticks v.size := calibration v.m v.n v.b a
  have d : 2^k ∣ base w+Sync.ticks w.size := calibration w.m w.n w.b b
  obtain ⟨_,l⟩ := l
  obtain ⟨_,d⟩ := d
  rw [l,d,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    ←Nat.mod_add_mod _ (2^k) (key v.size v.m),q,Nat.mod_add_mod] at r
  exact ForwardLoom.History.cancel (Nat.two_pow_pos _) r

theorem Overlap.length (h : Overlap v w) : v.size=w.size := by
  rcases Nat.lt_trichotomy v.size w.size with a|a|a
  · exact False.elim (ForwardLoom.History.longer a (h.digits (v.size+2)
      (by unfold Duel.address;omega) (by unfold Duel.address;omega)))
  · exact a
  exact False.elim (ForwardLoom.History.longer a (h.symm.digits (w.size+2)
    (by unfold Duel.address;omega) (by unfold Duel.address;omega)))

theorem Overlap.arguments (h : Overlap v w) : v.m=w.m ∧ v.n=w.n ∧ v.t=w.t := by
  have l := h.length
  have e := h.digits (Duel.address v.size) (Nat.le_refl _) (by rw [l];omega)
  rw [←l] at e
  have f : v.m=w.m := ForwardLoom.History.count (N:=v.size)
    (by dsimp [size,Duel.size];omega) (by dsimp [size,Duel.size];omega)
    (by rw [l];dsimp [size,Duel.size];omega) e
  have r := h.right
  rw [v.position,w.position,l,f] at r
  exact ⟨f,by dsimp [size,Duel.size] at l;omega,by omega⟩

private theorem shifted (N : Nat) :
    Sync.template N true=Sync.template N false+2^(Duel.address N+1) := by
  have h := Nat.le_mul_of_pos_left (Sync.wait N) (Nat.two_pow_pos (Duel.address N+2))
  rw [Sync.template,Sync.template,formula,formula,digit,digit,digit,digit,
    Nat.pow_succ 2 (Duel.address N)]
  simp only [Bool.toNat_true,Bool.toNat_false]
  omega

theorem different (m n t : Nat) :
    Rightmost (ray ⟨m,n,true,t⟩) (ray ⟨m,n,false,t⟩) (cut (Duel.size m n)) := by
  unfold ray epoch
  dsimp only [size]
  rw [shifted,Ruler.add,Ruler.add _ _ t]
  exact Ruler.front ((seed program).front _ _) _

theorem Overlap.unique (h : Overlap v w) : v=w := by
  obtain ⟨m,n,b,t⟩ := v
  obtain ⟨i,j,c,u⟩ := w
  obtain ⟨a,d,r⟩ := h.arguments
  dsimp only at a d r
  subst i j u
  cases b <;> cases c
  · rfl
  · exact False.elim ((different m n t).1 (h.common _ (Int.le_refl _) (Int.le_refl _)).symm)
  · exact False.elim ((different m n t).1 (h.common _ (Int.le_refl _) (Int.le_refl _)))
  rfl

end Rule30.SparseTag.History.Visit
