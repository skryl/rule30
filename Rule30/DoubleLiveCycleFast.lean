import Rule30.DoubleLiveCycleSetup

/-!
An executable form of the moving suffix compiler. Evaluate one packed
word for each candidate period, replacing the recursively nested frame
queries in the abstract layout. The first pass uses a small depth.
On a miss the unconditional upper bound gives the identical answer.
-/
namespace Rule30.HeadContact
open Rotor.Front.Pair.Compass.Switch (Strip)
open Double (power power_sweep)

def distanceProbe (i d : Nat) :=
  let w := power (2^i) (2^d)
  Odometer.first (fun k => w.testBit (d-1-k)) d

theorem distanceProbe_eq (i d : Nat) :
    distanceProbe i d=min d (single.clock.tap i) := by
  let w := power (2^i) (2^d)
  let f (k : Nat) := w.testBit (d-1-k)
  let a := Odometer.first f d
  let b := single.clock.tap i
  have base : Strip single.seed (-↑d) (2^d) := by
    intro j
    change Rule30.Counter.one (-↑d+↑j)=_
    rw [Rule30.Counter.one,Nat.testBit_two_pow]
    exact decide_eq_decide.mpr (by omega)
  have e (k : Nat) (l : k<d) : f k=single.clock.state (2^i) k := by
    rw [single.state,Train.memory,Train.phase,show single.period=1 by rfl,
      Nat.one_mul,show single.site=0 by rfl,
      show (0:Int)-1-↑k= -↑d+↑(d-1-k:Nat) by omega,base.after]
    unfold f w
    rw [power_sweep]
  obtain ⟨u,g,h⟩ := Odometer.first_spec f d
  change a≤d at u
  change Odometer.first f d=min d b
  by_cases l : b<a
  · have z := g b l
    rw [e b (by omega)] at z
    have c : single.clock.state (2^i) b=true := single.clock.high i
    rw [c] at z
    contradiction
  change a=_
  by_cases p : a<d ∧ a<b
  · have z := h ((e a p.1).trans (single.clock.prior i a p.2))
    change a=d at z
    omega
  omega

def fastDistance (i : Nat) :=
  let d := 4*i+8
  let k := distanceProbe i d
  if k<d then k+1 else distanceProbe i (2*2^i)+1

theorem fastDistance_eq (i : Nat) : fastDistance i=single.distance i := by
  have t := (single.bounds i).2
  rw [Train.spacing,show single.period=1 by rfl,Nat.one_mul,Train.distance] at t
  rw [fastDistance,distanceProbe_eq,distanceProbe_eq,Train.distance]
  split <;> omega

end Rule30.HeadContact

namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass
open Growth.Counter
open HeadContact (fastDistance fastDistance_eq single)
open Double.Live
open Double (power)

private def trial (m : Nat) : Nat → Nat
  | 0 => 5
  | k+1 =>
    let i := trial m k
    if m≤(fastDistance i-3)/2 then i else k+6

private theorem trial_eq (m k : Nat) : trial m k=Growth.trial m k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trial,Growth.trial,ih,fastDistance_eq];rfl

def fastIndex (m : Nat) := trial m (2*m)

theorem fastIndex_eq (m : Nat) : fastIndex m=Growth.index m := trial_eq m _

def fastPayload (n d : Nat) :=
  let i := trial (2*n) (4*n)
  let p := 2^i
  let s := (fastDistance i-3)/2+1-2*n
  let a := fastDistance (i+1)
  power (p*(4*(d/p)+3)+s-d) (2^a)

theorem fastPayload_eq (n d : Nat) : fastPayload n d=payload n d := by
  have period : (layout n).period 0=2^Growth.index (2*n) := by
    change 1*2^Growth.index (2*n)=_
    rw [Nat.one_mul]
  have len : width n=single.distance (Growth.index (2*n)+1) := by
    have a := aux n
    change (0:Int)-↑(single.distance (Growth.index (2*n)+1))= -↑(width n) at a
    omega
  have l (j : Nat) : Stop.launch 0 j true=4*j+3 := by simp [Stop.launch];omega
  rw [fastPayload,show 4*n=2*(2*n) by omega,trial_eq,← Growth.index,
    fastDistance_eq,fastDistance_eq,payload,prior,start,Stop.time,len,index,l,period]
  rfl

def fastJob (i j : Nat) : Job :=
  {Transfer.build i j with word := fastPayload (i+j) (delay i j)}

def fastEncoder := encoding fun w => fastJob (w.count true) (w.count false)

theorem fastEncoder_eq : fastEncoder=encoder := by
  have h : fastJob=job := by
    funext i j
    rw [fastJob,fastPayload_eq]
    rfl
  rw [fastEncoder,h]
  rfl

end Rule30.Two.LiveCycle
