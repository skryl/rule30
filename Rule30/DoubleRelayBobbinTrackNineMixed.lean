import Rule30.DoubleRelayBobbinTrackNineEven

/-! An arbitrary power-of-two sequence of mixed generations. Every test on the 64-command grid is 000 until the unique 111 at the final singleton. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

theorem mixedStep (h : 0<n) : iterateSource CTS.next (boundary P (mixed (n+n))) (20*(n+n)) =
    boundary P (mixed n) := by
  have v := Timing.sweep_cost P (mixed (n+n)) false (by decide)
  rw [mixedSize (by omega),if_neg (by decide),Nat.add_zero] at v
  rw [boundary,←v,Weave.step,Weave.Machine.exactly,halve,mixedSize (by omega),mixedThin h,
    show (n+n)%2=0 by omega]
  rfl

private theorem xHigh (g : j<8*n) (h : 0<n) (e : j%2=0)
    (r : High (boundary P (mixed n)) j) : j=0 := by
  have a := Timing.cut (boundary P (mixed n)) j (by
    change j<(Weave.input (mixed n)).length
    rwa [Weave.length,mixedSize h])
  rw [High,a.2] at r
  change (Weave.input (false::full (n-1)))[j]?=some true at r
  rw [Weave.input,List.flatMap_cons,←Weave.input] at r
  by_cases u : j<8
  · rw [List.getElem?_append_left (show j<(Weave.letter false).length from u)] at r
    have q : ∀i:Fin 8,(Weave.letter false)[i.val]?=some true → i.val=0 := by decide
    exact q ⟨j,u⟩ r
  rw [List.getElem?_append_right (show (Weave.letter false).length≤j from Nat.le_of_not_gt u),
    show (Weave.letter false).length=8 from rfl] at r
  exact False.elim (low (valid _) (by omega) r)

private theorem yHigh (g : j<12*n) (h : 0<n) (e : j%2=0)
    (r : High (boundary P (mixed n)) (8*n+j)) : j=2 := by
  have q := Weave.middleAt (machine P).compile (false,mixed n)
  change iterateSource CTS.next (boundary P (mixed n)) (8*(mixed n).length)=_ at q
  rw [mixedSize h] at q
  have v := Timing.sweep_cost P (mixed n) false (by decide)
  rw [Weave.cost,if_neg (by decide)] at v
  change 8*(mixed n).length+(ys false (mixed n)).length=20*(mixed n).length+0 at v
  rw [mixedSize h] at v
  rw [High,Code.plus,q,(Timing.cut _ j (by change j<(ys false (mixed n)).length;omega)).2] at r
  change (ys false (mixed n))[j]?=some true at r
  rw [mixed,one] at r
  by_cases u : j<12
  · rw [List.getElem?_append_left (show j<(record false false).length from u)] at r
    have z : ∀i:Fin 12,(record false false)[i.val]?=some true → i.val=2 := by decide
    exact z ⟨j,u⟩ r
  rw [List.getElem?_append_right (show (record false false).length≤j from Nat.le_of_not_gt u),
    show (record false false).length=12 from rfl] at r
  exact False.elim (low (even _ _) (by omega) r)

def Sample (d : Nat) := d=0 ∨ d=10 ∨ d=20

theorem early (p : n=2^k) (d0 : Sample d) (g : 0<i)
    (a : j+30+64*i=40*n+d) : ¬High (boundary P (mixed n)) j := by
  unfold Sample at d0
  induction k generalizing j n with
  | zero => rw [p,Nat.pow_zero] at a;omega
  | succ k ih =>
    have t : 0<2^k := Nat.two_pow_pos _
    rw [Nat.pow_succ,Nat.mul_two] at p
    by_cases s : j<8*n
    · intro e
      have := xHigh s (by omega) (by omega) e
      omega
    by_cases z : j<20*n
    · intro e
      rw [show j=8*n+(j-8*n) by omega] at e
      have := yHigh (by omega) (by omega) (by omega) e
      omega
    rw [High,show j=20*(2^k+2^k)+(j-20*n) by omega,p,Code.plus,mixedStep t]
    exact ih rfl (by omega)

theorem final (p : n=2^k) :
    iterateSource CTS.next (boundary P (mixed n)) (40*n-30)=Timing.warning P := by
  induction k generalizing n with
  | zero => subst n;exact Timing.last30 P (by decide) 1 (by decide)
  | succ k ih =>
    have t : 0<2^k := Nat.two_pow_pos _
    rw [Nat.pow_succ,Nat.mul_two] at p
    rw [show 40*n-30=20*(2^k+2^k)+(40*2^k-30) by omega,p,Code.plus,mixedStep t]
    exact ih rfl

end Rule30.DoubleRelay.Bobbin.Track.Nine
