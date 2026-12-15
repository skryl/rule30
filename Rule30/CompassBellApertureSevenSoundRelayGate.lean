import Rule30.TwoBarrington
import Rule30.CompassBellApertureSevenSoundReception

/-! A six-tick discharge from a five-state packet to a single
unprotected Rule 30 cell. The common lower half-row survives
even if all the cells farther east are arbitrary. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
open Rule30.Two.Feedback.Five (State Held Live packet eval load)
open Rule30.Two.Barrington (Cycle compile)
open Rule30.Pulse.Five (Formula)
open Routing.Op (LeftEq)
open Packet (Has)

def release : Routing.Op := ⟨6,8,80,4⟩
def accept (s : State) := decide (s.val<2)
def initial (a : Bool) : State := if a then 4 else 3

theorem guarded : release.Safe :=
  ⟨by decide,by decide,by decide +revert +kernel⟩

private theorem checked (s : State) :
    (Packet.evolve (Plan.Packed.join 1 8 80 (packet s)) 6).testBit 0=accept s := by
  decide +revert +kernel

theorem discharge {s : State} {x y : Row} (h : Held x (release.load y) s) :
    LeftEq (release.turn x) y ∧ release.turn x 0=accept s := by
  obtain ⟨p,g⟩ := Routing.Op.readied guarded h.base
  have j : Has x (-8) 8 80 := p
  have r := (j.append h.data).after (m:=1) 6 (by decide)
  exact ⟨g,(r 0 (by decide)).symm.trans (checked s)⟩

def prep (w : List Bool) (y : Row) : Row := fun i =>
  if i<0 then load w (release.load y) i else (packet 3).testBit i.toNat

def pins (x : Row) (w : List Bool) (y : Row) :=
  ∀ i : Int,i<7 → x i=prep w y i

private theorem head (a : Bool) (i : Fin 7) :
    (packet (initial a)).testBit i.val=(packet 3).testBit i.val := by
  decide +revert +kernel

theorem start {w : List Bool} {x y : Row} (h : pins x w y) :
    Live x w (release.load y) (initial (x 7)) := by
  constructor
  · intro i l
    rw [h i (by omega),prep,if_pos l]
  intro i l
  rw [Int.zero_add]
  by_cases e : i=7
  · subst i
    cases x 7 <;> decide +kernel
  rw [h i (by omega),prep,if_neg (by omega),show (i:Int).toNat=i by omega]
  exact head _ ⟨i,by omega⟩

def ticks (n : Nat) := 39*n+6
def shift (n : Nat) : Int := 18*↑n+2
def out (x : Row) (n : Nat) : Row := fun i => run x (ticks n) (i-shift n)

theorem terminal {w : List Bool} {x y : Row} (h : pins x w y) :
    LeftEq (out x w.length) y ∧
    out x w.length 0=accept (eval w (initial (x 7))) := by
  have g := discharge (start h).finish
  have e : release.turn (Recurrent.frame x (3*w.length))=out x w.length := by
    funext i
    change run (fun z => run x (13*(3*w.length)) (z-6*↑(3*w.length:Nat))) 6
      (i+6-8)=_
    rw [Recurrent.translate,←run_add,out,ticks,
      show 13*(3*w.length)=39*w.length by omega]
    congr 1
    unfold shift;omega
  rwa [e] at g

variable {α : Type}
def controls (f : Formula α) := compile f .a false
def program (f : Formula α) (v : α → Bool) := (controls f).map (Rule30.Two.Barrington.read v)
def count (f : Formula α) := (controls f).length

theorem length (f : Formula α) (v : α → Bool) : (program f v).length=count f := by
  rw [program,count,List.length_map]

private theorem truth (a b : Bool) :
    accept (Cycle.a.effect b (initial a))=(a && b) := by decide +revert +kernel

theorem readout (f : Formula α) (v : α → Bool) (a : Bool) :
    accept (eval (program f v) (initial a))=(a && f.eval v) := by
  change accept (Rule30.Two.Barrington.runPins v (compile f .a false) (initial a))=_
  rw [Rule30.Two.Barrington.correct,Bool.xor_false,truth]

theorem qualify {x y : Row} {f : Formula α} {v : α → Bool} (h : pins x (program f v) y) :
    LeftEq (out x (count f)) y ∧ out x (count f) 0=(x 7 && f.eval v) := by
  have g := terminal h
  rwa [length,readout] at g

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
