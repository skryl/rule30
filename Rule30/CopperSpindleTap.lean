import Rule30.CopperSpindleSource

/-! One literal generated cyclic-tag bit at a common command number and common position for the whole width. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
set_option Elab.async false

def table := (machine P).compile
def source (w : Word) := Weave.start table (input w)
def cost (w : Word) := Weave.clock table (input w) 1
def index (n : Nat) := 8*(8*(6*scale n)+4)+1
def read (w : Word) := (iterateSource CTS.next (source w) (cost w)).tape[index w.length]?

theorem letter (w : Word) (i : Nat) : (Weave.input w)[8*i+1]?=w[i]? := by
  induction w generalizing i with
  | nil => simp [Weave.input]
  | cons b u ih =>
    rw [Weave.input,List.flatMap_cons]
    cases i with
    | zero => cases b <;> rfl
    | succ i =>
      have z : (Weave.letter b).length=8 := by cases b <;> rfl
      rw [List.getElem?_append_right (by rw [z];omega),z,show 8*(i+1)+1-8=8*i+1 by omega]
      exact ih i

theorem wire (w : Word) : read w=some (active w) := by
  rw [read,source,cost,table,Weave.Machine.reached,index]
  exact (letter _ _).trans (middle w)

theorem raw (w : Word) : (panel w).length=20*w.length := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    rw [show panel (b::u)=chunk b++panel u by simp [panel],List.length_append,ih,
      show (chunk b).length=20 by cases b <;> rfl,List.length_cons];omega

theorem cells (w : Word) : (deck w).length=352*scale w.length+2-20*w.length := by
  have := bound w.length
  simp only [deck,left,right,field,side,List.length_append,size,raw,width,
    show (unit true).length=4 by rfl,List.length_map,List.length_singleton]
  omega

theorem letters (w : Word) : (install w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    rw [install,List.length_cons,List.length_cons,ih,List.length_cons];omega

def scriptCost (u : Word) :=
  (Weave.middle (Weave.stream table (true,install u))).length

theorem scriptLen (w : Word) :
    scriptCost w=16*w.length+12+8*(sub w).length := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    have e : Weave.stream table (true,install (b::u))=
        (table.write true false++table.write true b)++Weave.stream table (true,install u) := by
      simp [Weave.stream,install]
    have h : (Weave.middle (table.write true false++table.write true b)).length=
        16+8*(Track.emit P b).length := by cases b <;> decide
    rw [scriptCost,e,Weave.middle,List.flatMap_append,List.length_append,←Weave.middle,h,
      ←Weave.middle,←scriptCost,ih,show sub (b::u)=Track.emit P b++sub u by rfl,List.length_append,List.length_cons]
    omega

def stamp (n : Nat) := 32*(352*scale n+2-20*n)+20+8*(384*scale n+2)

theorem common (w : Word) : cost w=stamp w.length := by
  rw [cost,Weave.clock,Weave.clock,Weave.state,Weave.cost,input,←scriptCost,letters,
    scriptLen,cells,deckSize,stamp]
  omega

end Rule30.Copper.Spindle
