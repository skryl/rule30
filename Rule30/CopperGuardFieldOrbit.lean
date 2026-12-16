import Rule30.CopperGuardFieldStation

/-!
Whole-tape interpretation on the same orbit as the receiver,
including every repeated output command. Moving samples in
these proofs are separate from the fixed detector.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)
open Queue.Binary (parse Move)
open ForwardLoom.Bobbin (P)

def board (x y : Word) := (rig x.length y.length).sender (code x y)
def launch (x y : Word) := (rig x.length y.length).stamp (code x y)
def date (x y : Word) := (rig x.length y.length).tick (code x y)
def current (x y : Word) := state source (code x y)
def tape (x y : Word) := line source (code x y)
def endAt (x y : Word) := F (N x.length y.length) x y
def command (x y : Word) := R x.length y.length
def Access (x y : Word) (i : Nat) := live source (code x y) i
def Reads (x y : Word) (i j : Nat) (w : Word) :=
  let c := board x y
  parse c (rig x.length y.length).socket.width (c.row (launch x y i)) j w=true

variable (x y : Word)

theorem loaded : Queue.Binary.Loaded (board x y) source := (rig x.length y.length).loaded _

theorem length : (code x y).length=5*N x.length y.length+1 := by
  rw [code,input,load.length,(extent ..).1,sizes]

theorem timing (i : Nat) : tape x y i=[] ↔ true∉x ∧ endAt x y≤i := by
  rw [tape,code,finish,sizes];rfl

theorem access (i : Nat) : Access x y i ↔ true∈x ∨ i≤endAt x y := by
  rw [Access,code,alive,sizes];rfl

theorem early (i : Nat) (l : i≤endAt x y) : Access x y i := (access x y i).mpr (.inr l)

theorem ready :
    command x y+5*(y.length+4)+2<endAt x y := room _ _ _

theorem physical (i : Nat) (j : Int) :
    (board x y).row (launch x y i) j=run (row x y) (date x y i)
      (j-(rig x.length y.length).station+↑(date x y i)) :=
  (rig x.length y.length).moved _ _ _

theorem absolute (i : Nat) (h : Access x y i) :
    age 0 (code x y)+launch x y i=age i (tape x y i) :=
  (rig x.length y.length).absolute _ _ h

theorem earlier {i k : Nat} (h : Access x y k) (l : i<k) :
    date x y i<date x y k := (rig x.length y.length).earlier _ h l

theorem parsed (i : Nat) (h : Access x y i) (j : Nat) (v : Word) :
    Reads x y i j v ↔ i=j ∧ v=tape x y i := by
  obtain ⟨_,g,u⟩ := Queue.Binary.reaches (c:=board x y) rfl h
  exact Queue.Binary.parsed (board x y) g u j v

theorem advance (i : Nat) (h : Access x y (i+1)) :
    let c := board x y
    let t := launch x y i
    let z := current x y i
    Queue.Binary.State c z t ∧ Reads x y i i z.tape ∧
      ∃ k, 0<k ∧ (∀ d, Move c (Queue.Fast.shape source) (c.row t) d ↔ d=k) ∧
        t+k=launch x y (i+1) ∧ Queue.Binary.State c (CTS.next z) (t+k) :=
  (rig x.length y.length).advance _ _ h

theorem out (i : Nat) (l : i≤y.length+4) :
    let j := command x y+5*i
    ∃ v : Word, tape x y j=flag x::v ∧ tape x y (j+1)=v++(if flag x then P else []) := by
  have g := writes (a x.length y.length) (b x.length y.length) (r x.length y.length) x y i l
  dsimp only at g
  rw [sizes] at g
  exact g

theorem delivered (i : Nat) (l : i≤y.length+4) :
    let j := command x y+5*i
    ∃ v : Word, Reads x y j j (flag x::v) ∧
      Reads x y (j+1) (j+1) (v++(if flag x then P else [])) := by
  obtain ⟨v,g,e⟩ := out x y i l
  have f := ready x y
  exact ⟨v,(parsed _ _ _ (early x y _ (by omega)) _ _).mpr ⟨rfl,g.symm⟩,
    (parsed _ _ _ (early x y _ (by omega)) _ _).mpr ⟨rfl,e.symm⟩⟩

end Rule30.Copper.GuardField
