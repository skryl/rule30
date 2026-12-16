import Rule30.BobbinWeftCode
import Rule30.CopperGuardDuetSimulation
import Rule30.CopperGuardAtlasController
import Rule30.CopperGuardTrackOrigin

/-! A single board for each control and payload *length*. Its control
program and the queue compiler take literal copies of the input bits.
There is no payload-dependent change to the receiver. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase children)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

def lead (n : Nat) := 5*(2*Copper.GuardDuet.span (2^n*(n+1))+34)

variable (p : Task)

def index (n m : Nat) := lead n+duration p n m
def endAt (n m : Nat) := index p n m+capacity p.fields.length+6
def seed (x y : Word) := zeros (lead x.length)++circuit p x y

private theorem prefixed (x : Word) (n k : Nat) :
    line source (zeros (lead n)++x) (lead n+k)=line source x k ∧
    phase (lead n+k)=phase k := by
  have e := Fifo.sweep (w:=zeros (lead n)++x) (x:=zeros (lead n)) (y:=x) (t:=0) rfl
  rw [lows,show children []=[] from rfl,List.append_nil,zeros,copies.length,
    show [false].length=1 from rfl,Nat.one_mul,Nat.zero_add] at e
  have z : phase (lead n)=phase 0 := by
    apply Fin.ext
    change lead n%5=0
    unfold lead
    omega
  have u := Fifo.Circuit.follows (d:=0) (y:=x) z e k
  rw [Nat.zero_add] at u
  exact ⟨u,by apply Fin.ext;change (lead n+k)%5=k%5;unfold lead;omega⟩

theorem sourceHit (x y : Word) :
    Shot (seed p x y) (index p x.length y.length) p.raw (p.accept x) (values p x y) := by
  have e := prefixed (circuit p x y) x.length (duration p x.length y.length)
  exact ⟨e.2.trans (written p x y).1,e.1.trans (written p x y).2⟩

def rig (x : Word) (m : Nat) : Board where
  program := source
  fs := Copper.GuardAtlas.code p.accept x
  seed := 0
  flip := false
  index := index p x.length m
  width := capacity p.fields.length
  k := 3*2^capacity p.fields.length
  room := by
    rw [Copper.GuardAtlas.physicalLength,index,lead]
    omega

theorem labels (x : Word) (m : Nat) :
    (rig p x m).good=p.accept x ∧ (rig p x m).target=p.accept x := by
  have e : (rig p x m).good=p.accept x := Copper.GuardAtlas.correct _ _
  refine ⟨e,?_⟩
  rw [Board.target,e,show (rig p x m).flip=false from rfl]
  simp

variable (x y : Word)

def active := Queue.Flare.Focus.Path.live source (seed p x y)
def date := (rig p x y.length).commandAt (seed p x y)

theorem last (i : Nat) : line source (seed p x y) i=[] ↔
    p.accept x=true ∧ endAt p x.length y.length≤i := by
  have g := sourceHit p x y
  cases z : p.accept x with
  | false =>
    rw [z] at g
    cases c : p.raw with
    | false =>
      rw [c] at g
      have h : Hit (seed p x y) (index p x.length y.length) false (values p x y) := g
      have e := exactEnd h i
      rw [fields] at e
      exact e
    | true =>
      rw [c] at g
      exact iff_of_false (g.unlimited (p.safe c x y z) i) (fun h => Bool.false_ne_true h.1)
  | true =>
    rw [z] at g
    have e := exactEnd g.positive i
    rw [fields] at e
    exact e

theorem through {i : Nat} (h : i≤endAt p x.length y.length) : active p x y i := by
  intro j a z
  have g := ((last p x y j).mp z).2
  omega

theorem matched : (rig p x y.length).Matches (seed p x y) := by
  have e := (sourceHit p x y).2
  refine ⟨through _ _ _ (show index p x.length y.length+1≤endAt p x.length y.length by
    unfold endAt;omega),?_,?_⟩
  · obtain ⟨z,g⟩ := mark p.raw (p.accept x) (values p x y)
    refine ⟨z,?_⟩
    rw [(labels _ _ _).2]
    exact e.trans g
  change (line source (seed p x y) (index p x.length y.length)).length≤capacity p.fields.length
  rw [e,←fields p x y]
  exact routeBound _ _ _

end Rule30.ForwardLoom.Bobbin.Weft
