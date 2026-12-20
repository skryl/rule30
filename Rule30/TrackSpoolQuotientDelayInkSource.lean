import Rule30.TrackSpoolQuotientDelayInkWrite

/-!
A fixed four-command cyclic tag program on a restricted encoding.
A full sweep first generates two arbitrary heads and an arbitrary
mixed suffix. The two further commands each append a 1 iff selected.
The two writes compact against the end of the unchanged suffix.
Their slots do not constitute an indefinitely reusable queue.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def table : CTS.Program := ⟨4,by decide,fun i => [decide (i.val≠1)]⟩
def entry : Fin table.size := ⟨0,by decide⟩
def readyPhase : Fin table.size := ⟨2,by decide⟩
def blocks : Word → Word
  | [] => []
  | b::w => false::false::b::(!b)::blocks w
def input (a b : Bool) (w : Word) := a::(!a)::blocks (b::w)

theorem groups (w : Word) :
    Tag.writes table readyPhase (blocks w)=w ∧
    Tag.rotate (p:=table) readyPhase (blocks w).length=readyPhase := by
  have e : Tag.next (p:=table) (Tag.next (p:=table) (Tag.next (p:=table)
      (Tag.next (p:=table) readyPhase)))=readyPhase := rfl
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    simp only [blocks,Tag.writes,List.length_cons,Tag.rotate,e,ih.1,ih.2]
    cases b <;> exact ⟨rfl,trivial⟩

theorem sweep (a b : Bool) (w : Word) :
    Tag.state table entry (input a b w)=⟨readyPhase,a::b::w⟩ := by
  have g := Tag.sweep (p:=table) entry (input a b w) []
  have e : Tag.next (p:=table) (Tag.next (p:=table) entry)=readyPhase := rfl
  rw [List.append_nil,List.nil_append] at g
  rw [Tag.state,g,input,List.length_cons,List.length_cons,Tag.rotate,Tag.rotate,
    Tag.writes,Tag.writes,e,(groups _).1,(groups _).2]
  cases a <;> rfl

def observe (n : Nat) (x : Row) : CTS.Config table := ⟨entry,readOut n x⟩

theorem result (a b : Bool) (w : Word) :
    let c := Tag.state table entry (input a b w)
    let x := source a b w
    let t := date a b w
    let y := frame x t
    let z := frame x (t+13)
    c.tape=readIn w.length y ∧
    y (-10)=false ∧ y (-6)=false ∧
    (∀r≤13,Keeps (frame y r) w) ∧
    z (-10)=(y 8 || y (-5)) ∧ z (-6)=(y 8 && y (-5)) ∧
    observe w.length z=CTS.next (CTS.next c) := by
  obtain ⟨k,s,u,e,d,g⟩ := write a b w
  obtain ⟨p,q,_⟩ := setup (entered a b w).1
  dsimp only
  rw [sweep]
  refine ⟨u.symm,k,s,e,?_,?_,?_⟩
  · exact d.1.trans (show (a || b)=(pulse a b w 8 || pulse a b w (-5)) by rw [p,q])
  · exact d.2.trans (show (a && b)=(pulse a b w 8 && pulse a b w (-5)) by rw [p,q])
  rw [observe,g]
  cases a <;> cases b <;> simp [request,CTS.next,table,readyPhase,entry] <;> decide

theorem identified (a b : Bool) (w : Word) (t : Nat)
    (h : mark (frame (source a b w) t) 0)
    (p : ∀r<t,¬mark (frame (source a b w) r) 0) :
    observe w.length (frame (source a b w) (t+13))=
      CTS.next (CTS.next (Tag.state table entry (input a b w))) := by
  obtain ⟨u,v⟩ := earliest a b w
  have k : t=date a b w := by
    have c : ¬t<date a b w := fun c => v _ c h
    have d : ¬date a b w<t := fun d => p _ d u
    omega
  rw [k]
  exact (result a b w).2.2.2.2.2.2

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
