import Rule30.BobbinHingeCompile

/-! A schedule for a matched head and a bound on accepting runs. All four fields are independent of the detector. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Fifo.Gear.Counter.Coda (raw date)
open Fifo.Gear.Counter.Exit (rounds)
set_option Elab.async false
set_option maxRecDepth 5000

structure Test where
  accept : Word → Bool
  input : Word → Word
  command : Nat → Nat
  space : Nat → Nat
  room : ∀n,Weft.lead n≤command n
  front : ∀x,(line source (input x) (command x.length)).head?=some (accept x)
  narrow : ∀x,(line source (input x) (command x.length)).length≤space x.length
  enough : ∀x,accept x=true → line source (input x) (command x.length+space x.length)=[]
  correct : ∀x i,line source (input x) i=[] → accept x=true

theorem blankAt {w : Word} {i j : Nat} (a : line source w i=[]) (b : i≤j) :
    line source w j=[] := by
  have e := blank w i (j-i) a
  rw [Nat.add_sub_of_le b] at e
  exact e

variable (q : Job) (f : Word → Bool)

def control (n : Nat) := offset q f n+probe q
def restart (x : Word) := offset q f x.length+resume q (f x)

theorem probeEnough : width q≤probe q := Nat.le_trans (enough q) (Nat.le_add_right _ _)

theorem expired (x : Word) (a : f x=true) :
    line source (seed q f x) (restart q f x)=[] := by
  rw [restart,tracks q f x (first q _),a,stops]

theorem unlimited (x : Word) (a : f x=false) (j : Nat) :
    line source (seed q f x) j≠[] := by
  intro e
  have g := blankAt (j:=offset q f x.length+(width q+j)) e (by omega)
  rw [tracks q f x (Nat.le_add_right _ _),a] at g
  exact persists q _ g

def task : Test where
  accept := f
  input := seed q f
  command := control q f
  space _ := capacity q
  room _ := by unfold control offset;omega
  front x := by rw [control,tracks q f x (probeEnough q)];exact (selected q _).1
  narrow x := by rw [control,tracks q f x (probeEnough q)];exact measured q _
  enough x e := by
    apply blankAt (expired q f x e)
    have b := byThen q (f x)
    unfold restart control capacity
    omega
  correct x i h := by
    cases a : f x
    · exact (unlimited q f x a i h).elim
    rfl


end Rule30.ForwardLoom.Bobbin.Hinge
