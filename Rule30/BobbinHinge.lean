import Rule30.ForwardLoomBobbinCoda
import Rule30.BobbinShuntResult

/-! A synchronized counter controller. The preparation is independent of the bit entering the changing register. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Fifo.Gear.Counter.Coda (raw date)
open Fifo.Gear.Counter.Exit (rounds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear.Counter.Coda (wait)

structure Job where
  laps : Nat
  destination : Word
  program : Tape
  depth : Nat
  survives : ∀i,line source destination i≠[]
  dispatch : ∀a, turns (scan 0 (raw laps program a)) depth=
    scan 0 (if a then [] else destination)

open Fifo.Gear.Counter.Coda (connects synchronized)

theorem prepare (n : Nat) (v : Word) (h : ∀i,line source v i≠[]) :
    ∃q : Job, q.laps=n ∧ q.destination=v ∧ q.depth=rounds n+5+wait := by
  obtain ⟨s,t,_,_,e⟩ := synchronized (Nat.le_refl wait)
  refine ⟨⟨n,v,connects (scan 0 v) (scan 0 []) s t,rounds n+5+wait,h,?_⟩,rfl,rfl,rfl⟩
  intro a
  rw [e]
  cases a <;> rfl

variable (q : Job)

def base (a : Bool) := raw q.laps q.program a
def width := (base q false).length
def final := date q.laps q.program (rounds q.laps)
def probe := final q+8377

theorem baseSize (a : Bool) : (base q a).length=width q := by
  rw [width,base,base,raw,raw,List.length_append,List.length_append,
    Fifo.Gear.Counter.cellLength,Fifo.Gear.Counter.cellLength]

theorem readyAt (m : Nat) : width q≤date q.laps q.program (m+1) := by
  induction m with
  | zero =>
    rw [width,base,raw,List.length_append,Fifo.Gear.Counter.cellLength,date,date,Nat.zero_add]
    exact Nat.le_refl _
  | succ m ih =>
    rw [date]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem enough : width q≤final q := by
  let k := rounds q.laps
  have m : 0<k := by unfold k rounds;omega
  have a := readyAt q (k-1)
  rw [Nat.sub_add_cancel m] at a
  exact a

theorem selected (a : Bool) :
    (line source (base q a) (probe q)).head?=some a ∧ phase (probe q)=3 :=
  (Fifo.Gear.Counter.Coda.decision q.laps q.program a).2

theorem reaches (a : Bool) :
    Fifo.read (base q a) (stamp (base q a) q.depth)=scan 0 (if a then [] else q.destination) := by
  rw [Fifo.exact]
  exact q.dispatch a

def resume (a : Bool) := stamp (base q a) (q.depth+1)

theorem stops : line source (base q true) (resume q true)=[] := by
  rw [resume,stamp,Fifo.produced,reaches]
  rfl

theorem persists (i : Nat) : line source (base q false) i≠[] := by
  intro a
  have h := (Fifo.halt (base q false)).mp ⟨i,a⟩
  rw [Fifo.Depth.drop _ q.depth] at h
  unfold base at h
  rw [q.dispatch] at h
  obtain ⟨t,e⟩ := (Fifo.halt q.destination).mpr h
  exact q.survives t e

theorem resumes :
    phase (resume q false)=phase q.destination.length ∧
    line source (base q false) (resume q false)=line source q.destination q.destination.length := by
  have s := congrArg State.write (reaches q false)
  rw [Fifo.read,Fifo.scan.write] at s
  have u := Fifo.scan.write 0 q.destination
  rw [Nat.zero_add] at u
  refine ⟨s.trans u,?_⟩
  have e := Fifo.produced q.destination 0
  rw [Nat.zero_add,show line source q.destination 0=q.destination from rfl] at e
  rw [resume,stamp,Fifo.produced,reaches,e]
  rfl


end Rule30.ForwardLoom.Bobbin.Hinge
