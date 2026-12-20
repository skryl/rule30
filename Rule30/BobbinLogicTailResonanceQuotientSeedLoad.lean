import Rule30.BobbinLogicTailResonanceQuotientSeed

/-! The bits occupy fixed positions at the start of the run. The
surrounding program is identical at every input width. No branch or
quotient is needed to construct the source word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Seed
open Action (rep)
open Drift (Sends convert realizes)
open Subst
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def prelude : Tape := [0,0,0,0]
def setup := prelude++(0::Twice.long)
def pulse : Tape := [3,4,4,3,2,4,4,4,1,4,0]
def panel (g : Bool → Tape) := convert setup pulse (left (code g))
def spacer := convert pulse setup []
def pilotWord := Twice.controller++rep Twice.cell 8
def delayed := convert prelude prelude pilotWord
def slots (w : Word) := w.flatMap fun b => [false,false,false,false,b]
def input (g : Bool → Tape) (w : Word) :=
  Energy.literal 0 (panel g)++(slots w++Energy.literal 0 (spacer++delayed))

theorem ports (w : Word) (u : Tape) :
    scan 0 (slots w++Energy.literal 0 u)=⟨0,rep [4] (w.count true)++u⟩ := by
  induction w with
  | nil => exact Energy.install _ _
  | cons b w ih =>
    change scan 0 (([false,false,false,false,b]++slots w)++_)=_
    rw [List.append_assoc,scan.append,List.count_cons]
    cases b
    · change pre [] (scan 0 (slots w++Energy.literal 0 u))=_
      rw [ih];rfl
    · change pre [4] (scan 0 (slots w++Energy.literal 0 u))=_
      rw [ih];simp [pre,rep]

theorem installed (g : Bool → Tape) (w : Word) :
    scan 0 (input g w)=⟨0,panel g++rep [4] (w.count true)++(spacer++delayed)⟩ := by
  rw [input,scan.append,Energy.install,List.append_assoc]
  change pre _ (scan 0 (slots w++_))=_
  rw [ports];rfl

theorem fill : Sends pulse [4] pulse tile := by apply Reel.sound;decide +kernel

theorem arm :
    Sends setup delayed [0,0,0,0,4,2,4,1,3,3,4] (Twice.head++Twice.small) := by
  have a : Sends prelude delayed prelude pilotWord := realizes _ _ _ rfl
  have b : Sends [0] pilotWord [4] (Twice.head++Twice.large) := by
    apply Reel.sound;decide +kernel
  exact a.thenRun (b.thenRun Twice.firstPass)

theorem prepare (g : Bool → Tape) (w : Word) :
    turns (scan 0 (input g w)) 11=stage (code g) (w.count true) := by
  have l : Sends setup (panel g) pulse (left (code g)) := realizes _ _ _ rfl
  have r : Sends pulse spacer setup [] := realizes _ _ _ rfl
  have a := (l.join (Fifo.Scale.copies fill (w.count true))).join (r.join arm)
  have k := Fifo.Scale.closes (p:=0) (q:=4) (i:=setup)
    (a:=panel g++rep [4] (w.count true)++(spacer++delayed)) (by rw [a.1];rfl)
  rw [a.2] at k
  rw [installed]
  exact k

theorem run (g : Bool → Tape) (w : Word) {n : Nat} {b : Bool}
    (h : w.count true=count n b) :
    turns (scan 0 (input g w)) (11+duration b)=
      ⟨finish b,g b++Memory.data (n+Ramp.label b)⟩ := by
  rw [turns.add,prepare,h,step]

theorem binary (g : Bool → Tape) (w : Word) {n : Nat} {b : Bool}
    (h : w.count true=count n b) :
    let x := input g w
    read x (stamp x (11+duration b))=⟨finish b,g b++Memory.data (n+Ramp.label b)⟩ := by
  dsimp only
  rw [Fifo.exact,run g w h]

theorem halt (g : Bool → Tape) (w : Word) {n : Nat} {b : Bool}
    (h : w.count true=count n b) :
    (∃t,line source (input g w) t=[]) ↔
      drains ⟨finish b,g b++Memory.data (n+Ramp.label b)⟩ := by
  rw [Fifo.halt,Depth.drop _ (11+duration b),run g w h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Seed
