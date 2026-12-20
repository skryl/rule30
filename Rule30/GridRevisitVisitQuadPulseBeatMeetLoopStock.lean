import Rule30.GridRevisitVisitQuadPulseBeatMeetLoop
import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramPeriod

/-!
An infinite sequence of instructions can be supplied as one initial row. Every finite input prefix is determined by finitely many whole instructions, even when deadlines and reload sizes vary.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Loop
open Field.Machine (localBack localJoin localField)
open Arithmetic (Agree)

abbrev Program := Nat → Op

variable {x y : Tape} {m : Nat}

private theorem bank_local (n : Nat) (h : Agree m x y) :
    Agree (152*n+m) (Charge.bank n x) (Charge.bank n y) := by
  unfold Charge.bank
  -- First prove the generic statement on already prepared suffixes.
  suffices ∀k : Nat, ∀u v : Tape, Agree m u v →
      Agree (152*k+m) (Charge.gains k u) (Charge.gains k v) from
    this n _ _ (localBack _ h)
  intro k u v q
  induction k with
  | zero => simpa using q
  | succ k ih =>
    have g := localField Wake.gain ih
    rw [show Field.width Wake.gain=152 by rfl,
      show 152+(152*k+m)=152*(k+1)+m by omega] at g
    exact g

private theorem arm_local (lo hi : Nat) (h : Agree m x y) :
    Agree (Mux.span lo hi+m) (Mux.arm lo hi x) (Mux.arm lo hi y) := by
  have a := localField Reset.route (localBack (stack 20) h)
  have b := bank_local (8*lo) a
  have c := localField Reset.turn (localBack (stack 5) b)
  have d := bank_local (8*hi) c
  rw [show Field.width Reset.route=354 by rfl,show Field.width Reset.turn=90 by rfl,
    show 152*(8*hi)+(90+(152*(8*lo)+(354+m)))=Mux.span lo hi+m by unfold Mux.span;omega] at d
  exact d

theorem Op.locality (o : Op) (h : Agree m x y) : Agree (o.size+m) (o.slot x) (o.slot y) := by
  have a := localJoin (Nat.testBit 8) 4 (localField Field.Pair.BoundaryPulse.Meet.bridge
    (localBack (stack 3) (arm_local o.lo o.hi h)))
  have b := localJoin word.testBit 126 (localBack pilot.reverse (localBack after.reverse a))
  have c := localJoin (Toggle.word o.b).testBit 31 b
  have d := localBack (stack (8*o.k)) c
  rw [show Field.width Field.Pair.BoundaryPulse.Meet.bridge=62 by rfl,
    show 31+(126+(4+(62+(Mux.span o.lo o.hi+m))))=o.size+m by unfold Op.size;omega] at d
  exact d

def prep (f : Program) (j : Nat) : Nat → Tape
  | 0 => empty
  | m+1 => (f j).slot (prep f (j+1) m)

def code (f : Program) (j : Nat) : Tape := fun i => prep f j (i+1) i

theorem coherent (f : Program) (j u v : Nat) (l : u≤v) : Agree u (prep f j u) (prep f j v) := by
  induction u generalizing j v with
  | zero => intro i e;omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      intro i e
      exact (f j).locality (ih (j+1) v (by omega)) i (by unfold Op.size;omega)

theorem open_code (f : Program) (j : Nat) : code f j=(f j).slot (code f (j+1)) := by
  funext i
  have e : Agree i (prep f (j+1) i) (code f (j+1)) := fun r l =>
    (coherent f (j+1) (r+1) i l r (by omega)).symm
  exact (f j).locality e i (by unfold Op.size;omega)

theorem same {f g : Program} {j k : Nat} (h : ∀i,f (j+i)=g (k+i)) :
    code f j=code g k := by
  have e (m : Nat) : prep f j m=prep g k m := by
    induction m generalizing j k with
    | zero => rfl
    | succ m ih =>
      rw [prep,prep,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i
  exact congrFun (e (i+1)) i

end Quad.Pulse.Beat.Toggle.Meet.Lane.Loop

end Rule30.Grid.Revisit.Visit
