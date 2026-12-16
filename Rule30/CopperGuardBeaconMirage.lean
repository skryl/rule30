import Rule30.CopperGuardBeaconFalse
import Rule30.CopperGuardSentinelExample

/-!
The obstruction applies even if the proposed detector insists
on an arbitrarily large number of checked incoming moves. On
a nonhalting orbit each false approach may begin as late as
desired. The same holds even after an actual halt.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open GuardSentinel (key)
open GuardFork (zeros)

variable (p : Program) (w : Word)

theorem continuation {u v n : Nat} (a : Reach p w u) (e : Travel p w u n v) :
    Reach p w v := by
  induction e with
  | zero => exact a
  | step _ g ih => exact .step ih g

theorem unrooted {x : Word} {k r t : Nat} (f : alignedStart p w x r)
    (h : Visit p x k t) (a : ¬Reach p w (replica p w x r k))
    {j u : Nat} (l : j≤k) (e : Travel p w (replica p w x r 0) j u) : ¬Reach p w u := by
  have b := (authentic p x h).1
  have v := trace p x (0+j) (fun i g => b i (by omega))
  rw [determined p w f v e,Nat.zero_add]
  intro c
  have q : Visit p x (j+(k-j)) t := by rw [Nat.add_sub_of_le l];exact h
  have y := replicaPath p w x (j:=j) f q
  rw [Nat.add_sub_of_le l] at y
  exact a (continuation p w c y)

theorem late (limit n : Nat) :
    let q := table p
    let y := line w
    ∃ s k u v,limit<s ∧ limit<u ∧ n≤k ∧ Travel q y s k u ∧
      appearance q y u v ∧ ∀ j t,j≤k → Travel q y s j t → ¬Reach q y t := by
  let q := table p
  let y := line w
  let x := line (zeros n)
  let k := marker p (zeros n) n
  obtain ⟨m,b,a⟩ := offChain q y limit
  obtain ⟨r,z,f⟩ := arbitrarilyLate q y x m
  obtain ⟨g,e⟩ := emptyAt p n
  obtain ⟨h,b1,g1,b2⟩ := atMarker p (zeros n) n g
  have l : n≤k := by
    unfold k marker
    have := (keyLaw q x (2*n)).1
    unfold q x at this
    omega
  have pair : Pair q x k (date q x k) (date q x (k+12)) := ⟨h,b1,g1,b2.mpr e⟩
  have j := appearanceOf q y f pair
  have u := Nat.lt_trans z (after q y x r k)
  have t : Travel q y (replica q y x r 0) k (replica q y x r k) := by
    have s : Visit q x (0+k) (date q x k) := by rw [Nat.zero_add];exact h
    have d := replicaPath q y x (j:=0) f s
    rw [Nat.zero_add] at d
    exact d
  exact ⟨_,k,_,_,Nat.lt_of_le_of_lt b (Nat.lt_trans z (after q y x r 0)),
    Nat.lt_of_le_of_lt b u,l,t,j,fun _ _ e v => unrooted q y f h (a _ _ u j) e v⟩

theorem control (limit n : Nat) :
    let q := table GuardSentinel.echo
    let y := line [true]
    ¬detector GuardSentinel.echo [true] ∧
    ∃ s k u v,limit<s ∧ limit<u ∧ n≤k ∧ Travel q y s k u ∧
      appearance q y u v ∧ ∀ j t,j≤k → Travel q y s j t → ¬Reach q y t :=
  ⟨mt (exactDetector _ _).mp GuardSentinel.never,late _ _ limit n⟩

end Rule30.Copper.GuardBeacon
