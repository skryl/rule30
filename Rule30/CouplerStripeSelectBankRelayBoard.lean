import Rule30.CouplerStripeSelectBankRelayTable

/-! At a load of the third tap, all three drive bits already
obey the clock table. The two lower taps and their high eastern
neighbors agree with a settled reference. -/
namespace Rule30.WriteChain.Select.Bank.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)
open Strip.Head.Train.Compare.Order.Bridge.Bank
open Rule30.WriteChain.Bank.ClockLoad (law digits fromLoad calibrated coordinates)

structure Board (x : Row) (s : Nat) : Prop where
  low : Source x s 30 4
  mid : Source x s 118 8
  top : Source x s 214124 16
  clock : ∀t,s≤t → law (t%4) (ray x t)

variable {x : Row} {s i t j h : Nat} {w : Nat → Bool} {q : Bool}

theorem below (f : installed x s 2 w q)
    (a : i<2) : Source x s (tap i) (interval i) := by
  let y := Strip.Head.Train.Compare.Order.Bridge.Bank.seed
  let t := phase s 2 w
  have e : (↑(tap i):Int)+1<↑(tap 2) := by
    obtain ⟨r,l,m⟩ := coordinates defect
    change rank y 0=30 at r
    change rank y 1=118 at l
    change rank y 2=214124 at m
    change (↑(rank y i):Int)+1<↑(rank y 2)
    rcases (show i=0 ∨ i=1 by omega) with p|p <;> rw [p] <;> omega
  let start := Strip.Head.Train.Compare.Order.Bridge.Bank.ready y i
  have z : start+interval i+1≤t := by
    have c : Strip.Head.Train.Compare.Order.Bridge.Bank.ready y 2≤t := enough _ _ _
    obtain ⟨r,l,m⟩ := coordinates defect
    change rank y 0=30 at r
    change rank y 1=118 at l
    change rank y 2=214124 at m
    unfold start interval Strip.Head.Train.Compare.Order.Bridge.Bank.ready
    unfold Strip.Head.Train.Compare.Order.Bridge.Bank.ready at c
    rw [m,show Strip.Head.Train.Compare.Order.Bridge.Bank.span 2=16 by rfl] at c
    rcases (show i=0 ∨ i=1 by omega) with p|p
    · rw [p,r,show Strip.Head.Train.Compare.Order.Bridge.Bank.span 0=4 by rfl];omega
    rw [p,l,show Strip.Head.Train.Compare.Order.Bridge.Bank.span 1=8 by rfl];omega
  have v := Strip.Head.Train.Compare.Order.Bridge.Bank.clock defect i
  have b : Source y (start+interval i+1) (tap i) (interval i) :=
    Quartet.start (fun _ d => v.guard d) v.flip
  have m (u : Nat) (l : s≤u) (k : Int) (a : k≤↑(tap i)+1) :
      ray x u k=ray y (t+(u-s)) k := by
    have r := follows f (u-s) k (by omega)
    rwa [Nat.add_sub_of_le l] at r
  refine ⟨?_,?_,?_⟩
  · intro u l
    rw [m _ l _ (by omega),b.zero _ (by omega)]
  · intro u l
    rw [m _ (by omega) _ (by omega),m _ l _ (by omega),
      show t+(u+interval i-s)=t+(u-s)+interval i by omega,b.flips _ (by omega)]
  rw [m _ (by omega) _ (by omega),b.stays (by omega)]

theorem third (f : installed x s 2 w q) : Board x s := by
  obtain ⟨a,b,c⟩ := coordinates defect
  change tap 0=30 at a
  change tap 1=118 at b
  change tap 2=214124 at c
  refine ⟨by have r := below f (i:=0) (by decide);rw [a] at r;exact r,
    by have r := below f (i:=1) (by decide);rw [b] at r;exact r,
    by have r := (Quartet.installedEngine f).source;rw [c] at r;exact r,?_⟩
  intro t l
  have e := fromLoad f (by decide) (t-s)
  rwa [Nat.add_sub_of_le l] at e

end Rule30.WriteChain.Select.Bank.Relay
