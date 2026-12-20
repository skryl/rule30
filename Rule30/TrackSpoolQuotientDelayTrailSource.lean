import Rule30.TrackSpoolQuotientDelayTrailEnter

/-!
Three conditional appends after one full cyclic tag sweep.
The next independent letter is on the same output row and the
newly written rank immediately changes how that letter evolves.
No unbounded sequence of such writes or halt detector follows.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

def table : CTS.Program := ⟨5,by decide,fun i => [decide (i.val≠1)]⟩
def entry : Fin table.size := ⟨0,by decide⟩
def readyPhase : Fin table.size := ⟨2,by decide⟩
def blocks : Word → Word
  | [] => []
  | b::w => false::false::false::b::(!b)::blocks w
def input (a b c d : Bool) (w : Word) := a::(!a)::blocks (b::c::d::w)

theorem groups (w : Word) :
    Tag.writes table readyPhase (blocks w)=w ∧
    Tag.rotate (p:=table) readyPhase (blocks w).length=readyPhase := by
  have e : Tag.next (p:=table) (Tag.next (p:=table) (Tag.next (p:=table)
      (Tag.next (p:=table) (Tag.next (p:=table) readyPhase))))=readyPhase := rfl
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    simp only [blocks,Tag.writes,List.length_cons,Tag.rotate,e,ih.1,ih.2]
    cases b <;> exact ⟨rfl,trivial⟩

theorem sweep (a b c d : Bool) (w : Word) :
    Tag.state table entry (input a b c d w)=⟨readyPhase,a::b::c::d::w⟩ := by
  have g := Tag.sweep (p:=table) entry (input a b c d w) []
  have e : Tag.next (p:=table) (Tag.next (p:=table) entry)=readyPhase := rfl
  rw [List.append_nil,List.nil_append] at g
  rw [Tag.state,g,input,List.length_cons,List.length_cons,Tag.rotate,Tag.rotate,
    Tag.writes,Tag.writes,e,(groups _).1,(groups _).2]
  cases a <;> rfl

def request (a : Bool) : Word := if a then [true] else []
def slots (x : Row) : Word := [x (-19),x (-17),x (-15)].takeWhile id
def observe (n : Nat) (x : Row) : CTS.Config table :=
  ⟨entry,(x (-21)::scheme.value x 0 n)++slots x⟩

theorem writes {a b c : Bool} {x : Row} (h : Output x a b c) :
    slots x=request a++request b++request c := by
  rw [slots,h.1,h.2.1,h.2.2]
  cases a <;> cases b <;> cases c <;> rfl

theorem output {a b c d : Bool} {x : Row} {w : Word}
    (s : scheme.Keeps (frame x 19) 0 w) (l : Next.Lane x a b c d) :
    observe w.length (frame x 19)=CTS.next (CTS.next (CTS.next
      (Tag.state table entry (input a b c d w)))) := by
  rw [observe,scheme.recover s,writes l.1,l.2.1,sweep]
  cases a <;> cases b <;> cases c <;>
    simp [request,CTS.next,table,readyPhase,entry] <;> decide

variable (a b c d : Bool) (w : Word)

theorem result :
    let t := time a b c d w
    let x := source a b c d w
    let y := frame x t
    let z := frame x (t+19)
    Head y a b c ∧ Blank y ∧
    (∀r≤20,scheme.Keeps (frame y r) 0 w) ∧ Output z a b c ∧
    z (-21)=d ∧ observe w.length z=CTS.next (CTS.next (CTS.next
      (Tag.state table entry (input a b c d w)))) ∧
    frame x (t+20) (-21)=(z (-21) ^^ z (-19)) := by
  obtain ⟨_,_,g,u,l,_⟩ := installed a b c d w
  have k := safe a b c d w
  dsimp only
  rw [Ruler.add,Ruler.add]
  exact ⟨g,u,k,l.1,l.2.1,output (k 19 (by decide)) l,
    l.2.2.2.trans ((congrArg (fun s => s ^^ (a || b || c)) l.2.1.symm).trans
      (congrArg (fun s => frame (pulse a b c d w) 19 (-21) ^^ s) l.1.1.symm))⟩

theorem intervention (e : Bool) :
    let y := put (pulse a b c d w) 8 e
    (∀r≤20,scheme.Keeps (frame y r) 0 w) ∧
    observe w.length (frame y 19)=CTS.next (CTS.next (CTS.next
      (Tag.state table entry (input e b c d w)))) ∧
    frame y 20 (-21)=(d ^^ (e || b || c)) := by
  obtain ⟨l,s⟩ := independent a b c d w e
  have k := fun r (h : r≤20) => scheme.visible (capacity b c d) r h s
  exact ⟨k,output (k 19 (by decide)) l,l.2.2.2⟩

theorem identified (t : Nat)
    (h : Spread.mark (frame (source a b c d w) t) 0)
    (p : ∀r<t,¬Spread.mark (frame (source a b c d w) r) 0) :
    observe w.length (frame (source a b c d w) (t+19))=
      CTS.next (CTS.next (CTS.next (Tag.state table entry (input a b c d w)))) := by
  obtain ⟨u,v⟩ := earliest a b c d w
  have k : t=time a b c d w := by
    have q : ¬t<time a b c d w := fun c' => v _ c' h
    have r : ¬time a b c d w<t := fun c' => p _ c' u
    omega
  rw [k]
  exact (result a b c d w).2.2.2.2.2.1

end Rule30.TrackSpool.Quotient.Delay.Trail
