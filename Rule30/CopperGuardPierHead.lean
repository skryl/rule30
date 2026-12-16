import Rule30.CopperGuardPierVeto

/-!
After the entire initial raw tape has gone, the first generated
record begins with two or three lows and a high. Its current
queue length is at most twice the initial raw length.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

open Track (machine)
open Track.Shape (table)

def lead (w : Word) : Bool := w[1]?.getD false
def index (w : Word) := w.length+(2+(lead w).toNat)

def Ready (p : Program) (w : Word) (j : Nat) :=
  live p w (j+1) ∧ (state p w j).tape.head?=some true ∧
    (state p w j).tape.length≤2*w.length

theorem prefaced (P w : Word) (b : Bool) :
    ∃v,Weave.middle (Weave.stream (machine P).compile (false,b::w))=
      List.replicate (2+b.toNat) false++true::v := by
  simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append]
  cases b
  · exact ⟨List.replicate 9 false++_,rfl⟩
  · exact ⟨List.replicate 8 false++_,rfl⟩

theorem skip {p : Program} (b : Bool) (v : Word) (i : Code.Position p) :
    (iterateSource CTS.next
      (⟨i,List.replicate (2+b.toNat) false++true::v⟩ : CTS.Config p)
      (2+b.toNat)).tape=true::v := by
  cases b <;> rfl

theorem record (P w : Word) (b : Bool) :
    Ready (table P) (Weave.input (b::w)) (index (Weave.input (b::w))) := by
  obtain ⟨v,e⟩ := prefaced P w b
  have a := GuardPrompt.first P (b::w)
  rw [e,List.length_append,List.length_replicate] at a
  have q : lead (Weave.input (b::w))=b := by cases b <;> rfl
  have s : (state (table P) (Weave.input (b::w)) (index (Weave.input (b::w)))).tape=
      true::v := by
    rw [state,index,q,Weave.length,Code.plus,←Track.Shape.start,Weave.middleAt,
        Weave.pivot,e]
    exact skip b v _
  refine ⟨?_,by rw [s];rfl,?_⟩
  · intro k l d
    have u := Track.halt_later (x:=CTS.initial (table P) (Weave.input (b::w))) d
      (Nat.le_of_lt_succ l)
    exact List.cons_ne_nil _ _ (s.symm.trans u)
  rw [s,Weave.length]
  omega

theorem fixed (x y : Nat) :
    Ready Track.Fixed.source (tape x y) (index (tape x y)) := by
  have l := GuardPrompt.many x y
  rw [GuardPrompt.records] at l
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil
    (List.length_pos_iff.mp (by omega : 0<(GuardPrompt.data x y).length))
  rw [show tape x y=Weave.input (GuardPrompt.data x y) from rfl,e]
  exact record Track.Fixed.P v b

end Rule30.Copper.GuardPier
