import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerOnset

/-! A stream of paired charges. The first charge
is a stored bit and the second its complement. Each pair consumes
exactly 133 units, while the intermediate physical count retains
the selected value. An arbitrary stream need not be periodic. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 2800
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (Machine West)
abbrev Bits := Nat → Bool

def cell (b : Bool) (s : RingScan.Tape) := install (direct b true) s

def pair (b : Bool) (s : RingScan.Tape) := cell b (cell (!b) s)

def approx (v : Bits) (i : Nat) : Nat → RingScan.Tape
  | 0 => fun _ => false
  | j+1 => pair (v i) (approx v (i+1) j)

def feed (v : Bits) (i : Nat) : RingScan.Tape := fun j => approx v i (j+1) j
def after (v : Bits) (i : Nat) := cell (!(v i)) (feed v (i+1))

variable {s t : RingScan.Tape} {x : Row} {v : Bits} {n m k d i j r : Nat} {b : Bool}

theorem cellLocal (e : Agree s t m) (b : Bool) :
    Agree (cell b s) (cell b t) (7333+m) := by
  have z := localDebit e (direct b true) 0
  rw [(schedule b true).2.2.1] at z
  exact z

theorem pairLocal (e : Agree s t m) (b : Bool) :
    Agree (pair b s) (pair b t) (14666+m) := by
  have z := cellLocal (cellLocal e (!b)) b
  rw [←Nat.add_assoc] at z
  exact z

theorem stable (v : Bits) (i j r : Nat) (l : j≤r) :
    Agree (approx v i j) (approx v i r) j := by
  induction j generalizing r i with
  | zero => intro _ e;omega
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      intro u e
      exact pairLocal (ih (i+1) r (by omega)) (v i) u (by omega)

theorem unfoldFeed (v : Bits) (i : Nat) : feed v i=pair (v i) (feed v (i+1)) := by
  funext j
  have h : Agree (approx v (i+1) j) (feed v (i+1)) j := by
    intro r l
    exact (stable v _ (r+1) j (by omega) r (by omega)).symm
  exact pairLocal h (v i) j (by omega)

theorem split (v : Bits) (i : Nat) : feed v i=cell (v i) (after v i) :=
  unfoldFeed v i

theorem unique {f g : Nat → RingScan.Tape} (a : ∀i,f i=pair (v i) (f (i+1)))
    (c : ∀i,g i=pair (v i) (g (i+1))) (i : Nat) : f i=g i := by
  have y (j i : Nat) : Agree (f i) (g i) j := by
    induction j generalizing i with
    | zero => intro _ l;omega
    | succ j ih =>
      intro r l
      rw [a i,c i]
      exact pairLocal (ih (i+1)) (v i) r (by omega)
  funext r
  exact y (r+1) i r (by omega)

theorem shift (e : ∀i,v (i+d)=v i) (i : Nat) : feed v (i+d)=feed v i := by
  apply unique (f:=fun i => feed v (i+d)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v (j+d),e,show j+d+1=j+1+d by omega]

theorem fixed (v : Bits) (i : Nat) : roll 0 (feed v i)=feed v i := by
  apply unique (f:=fun i => roll 0 (feed v i)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v j,pair,cell,cell,rollInstall,rollInstall]
  rfl

theorem safeCell (h : Safe 0 s r) (b : Bool) : Safe 0 (cell b s) (7333+r) := by
  have y := h.extend (direct b true)
  rw [(schedule b true).2.2.1] at y
  exact y

theorem safe (v : Bits) (i r : Nat) : Safe 0 (feed v i) r := by
  induction r generalizing i with
  | zero =>
    refine ⟨fixed v i,?_⟩
    intro x n _ h b t
    have z : Strip x n 715 (Carrier29.word false 0) := by
      rw [Strip,h,split]
      exact fun _ l => if_pos l
    have y := firstPass.still z (t:=t) (fun i _ => b i)
    have a := Route.small (by decide) (firstSafe ⟨t%29,by omega⟩)
    have g := a.period (s:=0+t) (t:=5+t) (by dsimp;omega) (by dsimp;omega)
    exact ⟨(y.take (by decide : 12≤715)).residue g.initial,by omega⟩
  | succ r ih =>
    rw [unfoldFeed]
    exact (safeCell (safeCell (ih (i+1)) (!(v i))) (v i)).short (by omega)

theorem safeAfter (v : Bits) (i r : Nat) : Safe 0 (after v i) r :=
  (safeCell (safe v (i+1) r) (!(v i))).short (by omega)

theorem fixedPeriods (f : roll 0 s=s) (j : Nat) :
    Rearm.preload (Rearm.carrier 0 (29*j)) s=s := by
  obtain ⟨y,h,q⟩ := mock s 0
  have z := idlePeriod (n:=2) (by decide) q (by rw [h,f]) 0 j
  rw [Nat.zero_add,Ruler.origin,h] at z
  rw [←z,←rewind (n:=2) (by decide) (fun i _ => q i),h,z]

theorem cellStep (h : Machine x n k (cell b s)) :
    Machine (frame x 5390) (n+7333) (k+b.toNat) s := by
  have a := (update (u:=direct b true) h).2
  obtain ⟨f,g,z,_⟩ := schedule b true
  rw [f,g,z,Bool.and_true] at a
  exact a

theorem pairStep (h : Machine x n k (feed v i)) :
    Machine (frame x 10780) (n+14666) (k+1) (feed v (i+1)) := by
  rw [unfoldFeed] at h
  have a := cellStep (cellStep h)
  rw [←Ruler.add,Nat.add_assoc n,Nat.add_assoc k,
    show (v i).toNat+(!(v i)).toNat=1 by cases v i <;> decide] at a
  exact a

theorem debitCell (h : Machine x n k (cell b s)) (f : roll 0 s=s)
    (e : 67≤k+b.toNat) :
    Machine (frame x 7333) (n+7333) (k+b.toNat-67) s := by
  have a := cellStep h
  have g := a.live
  rw [show 29*(k+b.toNat)=29*67+29*(k+b.toNat-67) by omega] at g
  have y := Rearm.common (s:=s) a.space g (by rw [fixedPeriods f];exact a.west)
  rw [←Ruler.add] at y
  exact y

theorem debitPair (h : Machine x n (133*(k+1)) (feed v i)) :
    Machine (frame x 14666) (n+14666) (133*k) (feed v (i+1)) := by
  rw [unfoldFeed] at h
  have z := debitCell h (safeAfter v i 0).fixed (by omega)
  have y := debitCell z (fixed v (i+1)) (by cases v i <;> simp <;> omega)
  rw [←Ruler.add,Nat.add_assoc n,
    show 133*(k+1)+(v i).toNat-67+(!(v i)).toNat-67=133*k by
      cases v i <;> simp <;> omega] at y
  exact y

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
