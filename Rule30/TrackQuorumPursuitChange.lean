import Rule30.TrackQuorumPursuitTwo
import Rule30.TrackPairReadAlgebra

/-! Any fixed choice between neighboring sites has at most one
eventually all-high Queue input. A periodic choice has none.
Both transitions 01 and 10 occur arbitrarily late. -/
namespace Rule30.TrackQuorum.Pursuit
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

variable {x y : Row} {s : Nat → Int} {a b i : Int} {c m t : Nat}

theorem west (e : Center.Edge x a) (d : Center.Edge y b) (p : Pair s i c)
    (h : Bright x s c) (g : Bright y s c) : b≤a := by
  by_cases l : b≤a
  · exact l
  let t := c+(a-i).toNat
  have r : c≤t := by unfold t;omega
  have u : a-t≤i := by unfold t;omega
  have f := Center.recover (x:=run x t) (y:=run y t) (i:=i+1)
    (n:=(i-(a-t)).toNat) (fun j _ => by
      rw [←run_add,←run_add,Int.add_sub_cancel]
      exact adjacent e d p h g (by omega))
  rw [Int.add_sub_cancel,show i-↑(i-(a-t)).toNat=a-t by omega,(e.after t).1,
    (d.after t).2 _ (by omega)] at f
  contradiction

theorem unique (e : Center.Edge x a) (d : Center.Edge y b)
    (p : Pair s i c) (h : Bright x s c) (g : Bright y s c) : a=b :=
  Int.le_antisymm (west d e p g h) (west e d p h g)

theorem only (p : CTS.Program) (w z : Word) (r : Pair s i c)
    (a b : Nat) (h : Bright ((Queue.code p).row w) s a)
    (g : Bright ((Queue.code p).row z) s b) : w=z := by
  have v := unique (TrackQuorum.edge p w) (TrackQuorum.edge p z)
    (show Pair s i (a+b+c) from fun t l => r t (by omega))
    (fun t l => h t (by omega)) (fun t l => g t (by omega))
  rw [Queue.start,Queue.start,Queue.stamp,Queue.stamp] at v
  have e : (Queue.panel p).P*Queue.launch 0 w=(Queue.panel p).P*Queue.launch 0 z := by omega
  have k := Nat.eq_of_mul_eq_mul_left (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _) e
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at k
  exact TrackPairRead.digit w z (by omega)

theorem low (e : Center.Edge x a) (p : Pair s i c) (b : Periodic s c m) (cut : Nat) :
    ∃u,cut<u ∧ run x u (s u)=false := by
  apply Classical.byContradiction
  intro g
  let t := c+cut+1
  have r : Bright x s t := by
    intro u l
    by_cases z : run x u (s u)=false
    · exact False.elim (g ⟨u,by unfold t at l;omega,z⟩)
    exact Bool.eq_not_of_ne z
  have d : Bright (run x m) s t := by
    intro u l
    rw [←run_add,Nat.add_comm m,←b.2 u (by unfold t at l;omega)]
    exact r _ (by omega)
  have a := unique e (e.after m) (show Pair s i t from fun v l => p v (by unfold t at l;omega)) r d
  have := b.1
  omega

def Often (g : Nat → Bool) (b : Bool) := ∀n,∃t,n<t ∧ g t=b

theorem switch {g : Nat → Bool} {b : Bool} (h : Often g b) (a : Often g (!b)) (cut : Nat) :
    ∃t,cut<t ∧ g t=b ∧ g (t+1)=(!b) := by
  obtain ⟨u,l,e⟩ := h cut
  obtain ⟨v,r,d⟩ := a u
  apply Classical.byContradiction
  intro w
  have q (n : Nat) : g (u+n)=b := by
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [←Nat.add_assoc]
      by_cases y : g (u+n+1)=b
      · exact y
      exact False.elim (w ⟨_,by omega,ih,Bool.eq_not_of_ne y⟩)
  have y := q (v-u)
  rw [Nat.add_sub_of_le (by omega),d] at y
  exact (Bool.not_eq_self _).mp y

theorem transitions (e : Center.Edge x a) (p : Pair s i c) (r : Periodic s c m)
    (b : Bool) (cut : Nat) :
    ∃t,cut<t ∧ run x t (s t)=b ∧ run x (t+1) (s (t+1))=(!b) := by
  have h (z : Bool) : Often (fun t => run x t (s t)) z := by
    intro n
    cases z
    · exact low e p r n
    have q : Slow s (c+n+1) := by
      intro t l
      rcases p t (by omega) with g|g <;> rcases p (t+1) (by omega) with k|k <;> omega
    obtain ⟨t,l,v⟩ := high e q i (i+1)
      (fun t h => by rcases p t (by omega) with g|g <;> omega)
      (fun t h => by rcases p t (by omega) with g|g <;> omega)
    exact ⟨t,by omega,v⟩
  exact switch (h _) (h _) _

end Rule30.TrackQuorum.Pursuit
