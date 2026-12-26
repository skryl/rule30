import Rule30.SuccinctBalanceThirdPad

/-! A stock of three independent bits per record. The middle
field separates their addition from three compensating charges.
Each finite prefix is independent of the rest of the stock. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Triple
open Rearm (Machine West)

abbrev Input := Bool × Bool × Bool
abbrev Plan := Nat → Input

def sum (a : Input) := a.1.toNat+a.2.1.toNat+a.2.2.toNat

def tail (a : Input) (s : RingScan.Tape) := cell (!a.1) (cell (!a.2.1) (cell (!a.2.2) s))
def stage (a : Input) (s : RingScan.Tape) :=
  cell a.1 (cell a.2.1 (cell a.2.2 (spare (tail a s))))

def approx (v : Plan) (i : Nat) : Nat → RingScan.Tape
  | 0 => fun _ => false
  | j+1 => stage (v i) (approx v (i+1) j)
def feed (v : Plan) (i : Nat) : RingScan.Tape := fun j => approx v i (j+1) j

variable {s t : RingScan.Tape} {m r i j d : Nat} {v : Plan}

theorem small (a : Input) : sum a<4 := by
  unfold sum
  cases a.1 <;> cases a.2.1 <;> cases a.2.2 <;> decide

theorem local6 (e : Agree s t m) (a : Input) :
    Agree (stage a s) (stage a t) (44713+m) := by
  have g := localPad (cellLocal (cellLocal (cellLocal e (!a.2.2)) (!a.2.1)) (!a.1))
  have y := cellLocal (cellLocal (cellLocal g a.2.2) a.2.1) a.1
  simp only [←Nat.add_assoc] at y
  exact y

theorem stable (v : Plan) (i j r : Nat) (l : j≤r) :
    Agree (approx v i j) (approx v i r) j := by
  induction j generalizing r i with
  | zero => intro _ e;omega
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      intro u e
      exact local6 (ih (i+1) r (by omega)) (v i) u (by omega)

theorem unfoldFeed (v : Plan) (i : Nat) : feed v i=stage (v i) (feed v (i+1)) := by
  funext j
  have h : Agree (approx v (i+1) j) (feed v (i+1)) j := by
    intro r l
    exact (stable v _ (r+1) j (by omega) r (by omega)).symm
  exact local6 h (v i) j (by omega)

theorem unique {f g : Nat → RingScan.Tape} (a : ∀i,f i=stage (v i) (f (i+1)))
    (c : ∀i,g i=stage (v i) (g (i+1))) (i : Nat) : f i=g i := by
  have y (j i : Nat) : Agree (f i) (g i) j := by
    induction j generalizing i with
    | zero => intro _ l;omega
    | succ j ih =>
      intro r l
      rw [a i,c i]
      exact local6 (ih (i+1)) (v i) r (by omega)
  funext r
  exact y (r+1) i r (by omega)

theorem shift (e : ∀i,v (i+d)=v i) (i : Nat) : feed v (i+d)=feed v i := by
  apply unique (f:=fun i => feed v (i+d)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v (j+d),e,show j+d+1=j+1+d by omega]

theorem fixed (v : Plan) (i : Nat) : roll 0 (feed v i)=feed v i := by
  apply unique (f:=fun i => roll 0 (feed v i)) _ (unfoldFeed v)
  intro j
  dsimp only
  rw [unfoldFeed v j]
  unfold stage tail spare cell
  rw [rollInstall,rollInstall,rollInstall,rollPrep firstPass (by decide),
    rollInstall,rollInstall,rollInstall]

theorem safe (v : Plan) (i r : Nat) : Safe 0 (feed v i) r := by
  induction r generalizing i with
  | zero =>
    refine ⟨fixed v i,?_⟩
    intro x n _ h b t
    have z : Strip x n 715 (Carrier29.word false 0) := by
      rw [Strip,h,unfoldFeed]
      exact fun _ l => if_pos l
    have y := firstPass.still z (t:=t) (fun i _ => b i)
    have a := Route.small (by decide) (firstSafe ⟨t%29,by omega⟩)
    have g := a.period (s:=0+t) (t:=5+t) (by dsimp;omega) (by dsimp;omega)
    exact ⟨(y.take (by decide : 12≤715)).residue g.initial,by omega⟩
  | succ r ih =>
    rw [unfoldFeed]
    have a := safePad (safeCell (safeCell (safeCell (ih (i+1))
      (!(v i).2.2)) (!(v i).2.1)) (!(v i).1))
    exact (safeCell (safeCell (safeCell a (v i).2.2) (v i).2.1) (v i).1).short (by omega)

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
