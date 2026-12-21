import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialGuard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Boolean differences on independent literal inputs. Each mixed coefficient
is the XOR over all assignments, with any unused coordinates held fixed.
For positive arity the coefficient ignores an output complement.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Degree

abbrev Mask := Tape → Bool

def parity : Nat → Mask → Mask
  | 0,f => f
  | n+1,f => parity n (fun x => f (RingScan.replace x n false) ^^ f (RingScan.replace x n true))

theorem sum (n : Nat) (f g : Mask) (s : Tape) :
    parity n (fun x => f x ^^ g x) s=(parity n f s ^^ parity n g s) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have q : ∀a b c d : Bool, (a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d)) := by decide
    simp only [parity]
    rw [←ih]
    refine congrArg (fun f => parity n f s) ?_
    funext x
    exact q _ _ _ _

theorem neg (n : Nat) (h : 0<n) (f : Mask) (s : Tape) :
    parity n (fun x => !f x) s=parity n f s := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [parity]
    refine congrArg (fun f => parity n f s) ?_
    funext x
    exact (by decide : ∀u v : Bool,((!u) ^^ (!v))=(u ^^ v)) _ _

def literal (a : Tape → Tape) (j r : Nat) :=
  ∀x : Tape, let y := a (RingScan.replace x j false)
            let z := a (RingScan.replace x j true)
            (∀l<r,y l=z l) ∧ y r≠z r

open Rule30.Grid.Revisit.Visit

def traceAt (s : Tape) (t : Nat) :=
  Three.western (frame (Quad.Pulse.Beat.Toggle.board s) t)

theorem equation (s : Tape) (t : Nat) :
    traceAt s t=fillTrace (Quad.Pulse.Beat.Toggle.strip t) s := by
  obtain ⟨e,g⟩ := Quad.Pulse.Beat.Toggle.installed s
  rw [traceAt,Quad.Pulse.Beat.Toggle.action e,g]

theorem step (s : Tape) (t r : Nat) :
    traceAt s (t+1) (r+2)=(traceAt s t (r+2) ^^ (traceAt s t (r+1) || traceAt s t r)) := by
  rw [equation,Quad.Pulse.Beat.Toggle.historyStep,fillTrace,fill,push,←equation]

def sample (a : Tape → Tape) (t r : Nat) (x : Tape) := traceAt (a x) t r

theorem influence {a : Tape → Tape} (h : literal a j (r+1)) (t : Nat) (x : Tape) :
    let prop := fun y => sample a (t+1) (r+2) y ^^ sample a t (r+2) y
    (prop (RingScan.replace x j false) ^^ prop (RingScan.replace x j true))=
      !sample a t r (RingScan.replace x j false) := by
  obtain ⟨g,v⟩ := h x
  have b := fillLocalMany g (Quad.Pulse.Beat.Toggle.strip t) r (Nat.lt_succ_self _)
  have c := Machine.Fixed.delta (Quad.Pulse.Beat.Toggle.strip t) g
  have e := (by decide : ∀p q u v : Bool,p≠q → (u ^^ v)=(p ^^ q) → u≠v) _ _ _ _ v c
  dsimp only [sample]
  rw [step,step,equation _ t,equation _ t,←b]
  exact (by decide : ∀p q a b r : Bool,p≠q →
    (a ^^ (p || r) ^^ a ^^ (b ^^ (q || r) ^^ b))=(!r)) _ _ _ _ _ e

end Degree

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
