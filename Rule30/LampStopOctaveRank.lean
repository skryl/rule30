import Rule30.LampStopOctaveRankCold
import Rule30.LampStopOctaveHalfTriadArithmetic
import Rule30.TrackSpoolQuotientDelayPaceChargeWide
import Rule30.TrackSpoolQuotientDelaySelect

/-!
At the moving divider contact, three literal heads write a unary
population count onto three previously blank sites spaced by two.
The incoming low bit can be replaced on every unmodified surrounding
word. The second and third heads arise from a clock with additional
data-dependent cells. The one-site edit theorem concerns the first head.
-/
namespace Rule30.LampStop.Octave.Rank
open Half.Band (Idle)
open Half.Triad (majority)
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace
open Ruler (frame)

def Head (x : Row) (a b c : Bool) := x 8=a ∧ x (-13)=b ∧ x (-12)=c
def Blank (x : Row) := x (-19)=false ∧ x (-17)=false ∧ x (-15)=false
def Output (x : Row) (a b c : Bool) :=
  x (-19)=(a || b || c) ∧ x (-17)=majority a b c ∧ x (-15)=(a && b && c)

def input (a b c : Bool) := 2^19*(Charge.word a%2^27)+header b c
def written (a b c e : Bool) :=
  Select.advance (HiddenTile.Cascade.change (input a b c) 27 e) 19

private theorem check (a b c : Bool) :
    (input a b c).testBit 27=a ∧ (input a b c).testBit 6=b ∧
    (input a b c).testBit 7=c ∧
    (input a b c).testBit 0=false ∧ (input a b c).testBit 2=false ∧
    (input a b c).testBit 4=false ∧ ∀e : Bool,
    (written a b c e).testBit 0=(e || b || c) ∧
    (written a b c e).testBit 2=majority e b c ∧
    (written a b c e).testBit 4=(e && b && c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

variable {x : Row} {a b c : Bool} {m : Nat}

theorem gate (z : Strip x (-19) 19 seed)
    (h : Idle Half.clock x 0 (146+68*m))
    (v : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%256=slots b c%256) :
    Strip (frame x (146+68*m)) (-19) 46 (input a b c) :=
  HiddenTile.Pace.join (installed z h p) (v.trim (m:=27) (by cases a <;> decide) rfl)
    (by cases b <;> cases c <;> decide)

theorem starts (h : Strip x (-19) 46 (input a b c)) : Head x a b c ∧ Blank x := by
  obtain ⟨d,e,f,g,i,j,_⟩ := check a b c
  exact ⟨⟨(h 27 (by decide)).trans d,(h 6 (by decide)).trans e,(h 7 (by decide)).trans f⟩,
    (h 0 (by decide)).trans g,(h 2 (by decide)).trans i,(h 4 (by decide)).trans j⟩

theorem altered (h : Strip x (-19) 46 (input a b c)) (e : Bool) :
    Strip (frame (put x 8 e) 19) (-19) 8 (written a b c e) :=
  Select.steps (HiddenTile.Cascade.edit h 27 e) 19

theorem causal (h : Strip x (-19) 46 (input a b c)) (e : Bool) :
    Output (frame (put x 8 e) 19) e b c := by
  obtain ⟨_,_,_,_,_,_,s⟩ := check a b c
  obtain ⟨d,f,g⟩ := s e
  have z := altered h e
  exact ⟨(z 0 (by decide)).trans d,(z 2 (by decide)).trans f,(z 4 (by decide)).trans g⟩

theorem ordinary (h : Strip x (-19) 46 (input a b c)) : put x 8 a=x := by
  funext i
  rw [put]
  split
  · subst i;exact (starts h).1.1.symm
  rfl

theorem handoff (z : Strip x (-19) 19 seed)
    (h : Idle Half.clock x 0 (146+68*m))
    (v : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%256=slots b c%256) :
    let y := frame x (146+68*m)
    Head y a b c ∧ Output (frame y 19) a b c ∧ ∀e,Output (frame (put y 8 e) 19) e b c := by
  have g := gate z h v p
  have r := causal g a
  rw [ordinary g] at r
  exact ⟨(starts g).1,r,causal g⟩

end Rule30.LampStop.Octave.Rank
