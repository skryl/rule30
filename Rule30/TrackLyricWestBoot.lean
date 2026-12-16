import Rule30.TrackLyricWestProgram

/-! Every Track input begins with the same productive high. Initializing
the date register uses only the raw tape length. It then evolves by
reading one ordinary Rule 30 cell at each date, without further input. -/
namespace Rule30.TrackLyric.West.Clock
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1200

def boot (p : CTS.Program) (n : Nat) := period p*(1+8^n*39268272548)
def initial (p : CTS.Program) (n : Nat) := boot p n+1

theorem firstBit {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (u : List α) :
    ∃v,Weave.input (a.input c u)=true::v := by
  have data : ∃s v,mark true u++[Sym.last]=s::v ∧ s≠Sym.junk := by
    cases u with
    | nil => exact ⟨.last,[],rfl,by simp⟩
    | cons x u => exact ⟨.cell true x,_,rfl,by simp⟩
  obtain ⟨s,v,r,y⟩ := data
  obtain ⟨m,d⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (a.positive y))
  rw [Alphabet.input,Alphabet.raw,r,Alphabet.tape_cons,Alphabet.block,Track.frame,d,
    Track.Z,List.replicate_succ,List.cons_append,List.cons_append,List.cons_append]
  exact ⟨_,rfl⟩

theorem initialBody (P : Word) :
    Queue.body (Queue.production (Shape.table P) (3*0) true)=39268272548 := by
  change Queue.body [false,false,true,false,false,false,false,false,false,false,false,false]=39268272548
  decide +kernel

theorem start (P : Word) (v : Word) :
    opening (Shape.table P) (true::v) 1 (boot (Shape.table P) (true::v).length) ∧
      Empty.expanded (Shape.table P) (true::v) 1 := by
  have c : Queue.cost (Shape.table P) (3*0) true v=1+8^(true::v).length*39268272548 := by
    simp only [cost,waitTime,Bool.not_true,Bool.false_eq_true,if_false,Nat.pow_zero,Nat.zero_add,initialBody]
  have o : opening (Shape.table P) (true::v) 0 0 := .start
  have b := advance o (v:=v) (a:=true) rfl
  simp only [c,Nat.zero_add] at b
  have a := (Empty.charged (w:=true::v) (u:=v) (k:=0) rfl (Empty.writes P).1).2
  have z : Empty.tailAt (Shape.table P) (true::v) 0=(true::v).length :=
    Nat.zero_add _
  rw [Empty.writing,z] at a
  exact ⟨b,a⟩

theorem universal (P w : Word) (a : ∃v,w=true::v) :
    let p := Shape.table P
    accepts p (initial p w.length) ((Queue.code p).row w) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨v,rfl⟩ := a
  exact complete (by simp) (start P v).1 (start P v).2

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    accepts Fixed.source (initial Fixed.source w.length) (Fixed.encoding.row w) ↔
      Two.CM.Terminates p s :=
  (universal Fixed.P _
    (firstBit (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twin (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
    let q := Twin.Fixed.program
    accepts q (initial q w.length) ((Queue.code q).row w) ↔ Two.CM.Terminates p s :=
  (universal Twin.Fixed.P _
    (firstBit (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackLyric.West.Clock
