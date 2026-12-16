import Rule30.CouplerChorusReach

/-! The unused western part of the initial packet constrains how
deep a later return can go. It gives a speed bound on any test
that waits for this particular restored corridor. -/
namespace Rule30.Coupler.Chorus
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit probe
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open QueueVeto.FuseLine (relay)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Queue.Flare (probe phase center same)
open QueueVeto.FuseLine (front path)

private theorem nonneg (i : Int) : 0≤probe i := by
  unfold probe
  repeat' first | split | omega

set_option maxHeartbeats 1200000 in
private theorem contrast : ∀j : Fin 143,j.val≠0 →
    bit (24+probe j.val+↑j.val)≠bit (24+probe j.val) := by decide +kernel

def testAt (t : Nat) : Int :=
  -43+probe ((40*↑t)%143)-143*((3*↑t)/286+1)

theorem speed (t : Nat) : -372≤2*testAt t+3*↑t ∧ 2*testAt t+3*↑t< -7 := by
  have l := nonneg ((40*↑t)%143)
  have h := Queue.Flare.small ((40*↑t)%143)
  unfold testAt;omega

theorem scar {x : Row} (h : live x (-1)) (k : Nat) :
    let t := 2^k
    Ruler.frame x t (testAt t)≠x (testAt t) := by
  let t := 2^k
  let r := (40*↑t:Int)%143
  let j : Fin 143 := ⟨r.toNat,by unfold r;omega⟩
  have e : (j.val:Int)=r := by dsimp [j,r];omega
  have nz : j.val≠0 := by have u := Queue.Flare.odd k;change r≠0 at u;omega
  have c := contrast j nz
  rw [e] at c
  have wn : (0:Int)≤↑t := Int.ofNat_nonneg t
  have v := (speed t).2
  change Ruler.frame x t (testAt t)≠x (testAt t)
  rw [Ruler.frame,(path h t).1 _ (by unfold front center;omega),h.1 _ (by omega),
    same (j:=24+probe r+r) (by unfold phase front center testAt r;omega),
    same (i:=66+(testAt t- -1)) (j:=24+probe r) (by unfold testAt r;omega)]
  exact c

variable (P : Word) (j : Nat)

def period := (clock P).P*2^rank j

theorem reach : 2*span P j≤370+3*period P j := by
  have z := scar (Current.openPin P) (Queue.Flare.Focus.orderOf (Queue.Fast.raw (prog P))+rank j)
  have u : period P j=2^(Queue.Flare.Focus.orderOf (Queue.Fast.raw (prog P))+rank j) := by
    rw [period,show (clock P).P=(Current.ref P).P from rfl,
      Current.ref,Queue.Flare.Focus.power,Nat.pow_add]
  have e : testAt (period P j)≤(clock P).tap (rank j) := by
    apply Int.le_of_not_gt
    intro l
    have q := ((clock P).change (rank j)).2 _ l
    rw [Clock.row,←period,show (clock P).x=Current.yard P from rfl,u] at q
    exact z q
  have y := (Current.spanEq P j).1
  have h := (speed (period P j)).1
  omega

theorem multiple : stride P j=period P j*4 := by
  rw [stride,period,scale,Nat.mul_assoc]
  exact congrArg (Nat.mul _) (Nat.pow_add 2 (rank j) 2)

theorem estimate (h : 67≤j) : 26*hops (span P j)≤180+stride P j := by
  have e := (Current.geometry _ (Current.enough (P:=P) h)).2.2.1
  have v := reach P j
  rw [multiple]
  omega

end Rule30.Coupler.Chorus
