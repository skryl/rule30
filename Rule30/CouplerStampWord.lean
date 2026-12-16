import Rule30.CouplerStampResult

/-! The finite words read from a qualified edge high form
a prefix-free code, even across different attached lengths. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)
open Current (stamp span hops Hear spanEq slope carried stopped enough date Range place openPin)
open Surge (rank scale)

def name (Q : Word) : Word :=
  List.ofFn fun i : Fin (8*Q.length+58) => serial Q i.val

def hear (x : Row) (s : Int) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => run x i.val s

theorem length (P u : Word) : (name (label P u)).length=8*(P.length+u.length)+66 := by
  rw [name,List.length_ofFn,Seal.label,List.length_append,List.length_cons]
  omega

theorem free {Q R : Word} (g : List.IsPrefix (name Q) (name R)) : Q=R := by
  apply different
  intro i l
  rw [endPos,endPos] at l
  have y := g.getElem (i:=i) (by rw [name,List.length_ofFn];omega)
  simp only [name,List.getElem_ofFn] at y
  exact y

theorem finite (x : Row) (s : Int) (Q : Word) :
    Signature x s Q ↔
      ∃t,Chorus.Wake x s t ∧ hear (run x t) s (name Q).length=name Q := by
  unfold Signature
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  constructor
  · intro g
    apply List.ext_getElem
    · rw [hear,List.length_ofFn]
    intro i _ e
    rw [name,List.length_ofFn] at e
    simp only [hear,name,List.getElem_ofFn,←run_add]
    exact g i (by rw [endPos];omega)
  intro g i l
  rw [endPos] at l
  have y := congrArg (fun w : Word => w[i]?) g
  dsimp only at y
  rw [List.getElem?_eq_getElem (by rw [hear,List.length_ofFn,name,List.length_ofFn];omega),
    List.getElem?_eq_getElem (by rw [name,List.length_ofFn];omega)] at y
  simp only [hear,name,List.getElem_ofFn,←run_add,Option.some.injEq] at y
  exact y

end Rule30.Coupler.Stamp
