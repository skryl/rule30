import Rule30.GridRevisitPhaseDelayRateSlow
import Rule30.GridRevisitPhaseDelayRateFast
import Rule30.HiddenFollowPairStore

/-!
A fresh independent bit changes the pulse duration by 17 ticks
without changing the ray width or the input or output idle phases.
Repeat it twice to accumulate one period of the 34-clock receiver.
Each slot also has two separate masks that can start the pulse.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
open HiddenTile HiddenFollow
open Pair (Bits Pass Cycle Wave Initial Quiet)
open Ruler (frame)

def plate (b : Bool) := if b then 2^78*Slow.word+Relay.block false else Fast.word
def twice (b : Bool) := 2^428*plate b+plate b
def slot (a b c : Bool) := 2^390*twice c+Pair.cell a b
def cost (w : Bool) := 1054+34*w.toNat
def weight (w : Bits) : Nat → Nat
  | 0 => 0
  | k+1 => weight w k+(w k).toNat
def duration (w : Bits) (k : Nat) := 153+34*(31*k+weight w k)

set_option exponentiation.threshold 1300
set_option maxRecDepth 4096

theorem send (b : Bool) : Pass 428 (plate b) (357+17*b.toNat) := by
  cases b
  · exact Fast.passes
  exact (Pair.ordinary false).both Slow.passes (by decide +kernel)

theorem double (b : Bool) : Pass 856 (twice b) (714+34*b.toNat) := by
  have h : ∀b,Cycle (428+428) (twice b) := by decide +kernel
  have e := (send b).both (send b) (h b)
  rwa [show 357+17*b.toNat+(357+17*b.toNat)=714+34*b.toNat by omega] at e

theorem idle {a b : Bool} (h : (a && b)=false) (c : Bool) : Pass 1246 (slot a b c) (cost c) := by
  have v : ∀a b c,(a && b)=false → Cycle (390+856) (slot a b c) := by decide +kernel
  have e := (Pair.passive h).both (double c) (v a b c h)
  rwa [show 714+34*c.toNat+340=cost c by unfold cost;omega] at e

def root (j : Int) (k : Nat) := j+1246*↑k
def tape (j : Int) (x : Row) (f g w : Bits) : Row := fun p =>
  if p<j then x p else
    let k := (p-j).toNat/1246
    (slot (f k) (g k) (w k)).testBit ((p-j)%1246).toNat

def Holds (x : Row) (j : Int) (f g w : Bits) :=
  ∀k,Strip x (root j k) 1246 (slot (f k) (g k) (w k))

variable {x : Row} {j : Int} {f g w : Bits} {k t : Nat}

theorem held (j : Int) (x : Row) (f g w : Bits) : Holds (tape j x f g w) j f g w := by
  intro k i l
  rw [tape,if_neg (by unfold root;omega)]
  dsimp only
  rw [show (root j k+↑i-j).toNat/1246=k by unfold root;omega,
    show ((root j k+↑i-j)%1246).toNat=i by unfold root;omega]

theorem Holds.cell (h : Holds x j f g w) (i : Nat) :
    Strip x (root j i) 390 (Pair.cell (f i) (g i)) := by
  have v : ∀a b,Pair.cell a b<2^390 := by decide +kernel
  exact (Pair.split (n:=390) (m:=856) (u:=twice (w i)) (h i) (v _ _)).1

theorem next (j : Int) (k : Nat) : root j (k+1)=root j k+↑(1246:Nat) := by unfold root;omega

theorem Holds.through (h : Holds x j f g w) (a : ∀i,i<k → (f i && g i)=false)
    (r : Wave x (root j k) t) : Wave x j (t+34*(31*k+weight w k)) := by
  induction k generalizing t with
  | zero => simpa [root,weight] using r
  | succ k ih =>
    rw [next] at r
    have y := (idle (a k (by omega)) (w k)).relay (h k) r
    have z := ih (fun i l => a i (by omega)) y
    rwa [weight,show t+34*(31*(k+1)+(weight w k+(w k).toNat))=
      t+cost (w k)+34*(31*k+weight w k) by unfold cost;omega]

theorem Holds.cross (h : Holds x j f g w) (a : Initial f g k) :
    Wave x j (duration w k) := by
  obtain ⟨e,r⟩ := Bool.and_eq_true_iff.mp a.1
  have y := h.cell k
  rw [e,r] at y
  exact h.through a.2 (Pair.launch y)

theorem Holds.silent (h : Holds x j f g w) (a : ∀i,(f i && g i)=false) (t : Nat) :
    Quiet x j t := by
  have y (t k : Nat) : Strip (frame x t) (root j k) 1246
      (Pair.layer 1246 (slot (f k) (g k) (w k)) t) := by
    induction t generalizing k with
    | zero => rw [Ruler.origin];exact h _
    | succ t ih =>
      have r := (ih (k+1)).trim (m:=2) (by decide) ((idle (a (k+1)) (w (k+1))).1.parts t).2
      rw [next] at r
      exact (idle (a k) (w k)).1.step (ih k) r
  intro r _
  have z := (y r 0).trim (m:=2) (by decide) ((idle (a 0) (w 0)).1.parts r).2
  simpa [root] using z

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate
