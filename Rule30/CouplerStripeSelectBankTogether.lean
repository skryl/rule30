import Rule30.CouplerStripeSelectBankMarker
import Rule30.CouplerStripeSelectBankReset

/-! During the entire run after setup, the prepared lower data
determine exactly when the 01 pair returns, independently of the
address being written. Opposite program results then always choose
opposite writes at these common dates. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Gate (Op)
open Quartet (installedEngine)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap follows persist)

def interval := Strip.Head.Train.Compare.Order.Bridge.Bank.span

def ready (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (u : Nat) :=
  flag (seed xs n w b) (tap n) (date xs n+u+1)

theorem clock (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (u : Nat) :
    ready xs n w b (u+1) ↔ ¬ready xs n w b u ∧
      ray (seed xs n w b) (date xs n+u) (↑(tap n)-2)=false := by
  rw [ready,←Nat.add_assoc]
  exact feedback (installedEngine (loaded _ _ _ _)).source (Nat.le_add_right _ _)

theorem shared (xs : List Op) (n : Nat) (w : Nat → Bool) (b c : Bool) (u : Nat) :
    ready xs n w b u ↔ ready xs n w c u := by
  induction u with
  | zero =>
    exact ⟨fun _ => (branch xs n w c).2.1,fun _ => (branch xs n w b).2.1⟩
  | succ u ih =>
    rw [clock,clock,ih,follows (loaded xs n w b) u _ (by omega),
      follows (loaded xs n w c) u _ (by omega)]

theorem returns (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (u : Nat) :
    ∃k,u≤k ∧ k≤u+interval n ∧ ready xs n w b k := by
  have h := (installedEngine (loaded xs n w b)).source
  have a : interval n%2=0 := by unfold interval Strip.Head.Train.Compare.Order.Bridge.Bank.span;omega
  obtain ⟨v,l,p,d⟩ := found h (Nat.le_add_right _ u) a
  refine ⟨v-date xs n-1,by omega,by unfold interval;omega,?_⟩
  rwa [ready,show date xs n+(v-date xs n-1)+1=v by omega]

theorem uses (xs : List Op) (n : Nat) (w : Nat → Bool) (b : Bool) (u : Nat)
    (e : ready xs n w b u) :
    let x := seed xs n w b
    let t := date xs n+u+1
    let j : Int := tap n
    Visit x j t (ray x t j) true ∧
      Command (ray x (t+2)) (j+4) (ray x t j) := by
  have g := attempt (installedEngine (loaded xs n w b)).source
    (t:=date xs n+u+1) (by omega) _ true ⟨rfl,e⟩
  exact ⟨g,(issue g).1⟩

theorem split (xs : List Op) (n : Nat) (w : Nat → Bool) (b c : Bool)
    (a : Gate.follow xs b≠Gate.follow xs c)
    (u : Nat) (e : ready xs n w b u) :
    let x := seed xs n w b
    let y := seed xs n w c
    let t := date xs n+u+1
    let j : Int := tap n
    Visit x j t (ray x t j) true ∧ Visit y j t (!ray x t j) true := by
  have g := (uses xs n w c u ((shared _ _ _ b c _).mp e)).1
  have v := persist (loaded xs n w b) (loaded xs n w c) (u+1)
  unfold Strip.Head.Train.Compare.Order.Bridge.Bank.get at v
  rw [←Nat.add_assoc] at v
  have h := (show ∀d f p q : Bool,d≠f → (p ^^ q)=(d ^^ f) → q=(!p) by decide) _ _ _ _ a v
  rw [h] at g
  exact ⟨(uses xs n w b u e).1,g⟩

end Rule30.WriteChain.Select.Bank
