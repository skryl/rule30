import Rule30.DoubleRelayBobbinScriptLatchReader

/-! Each pair of ordinary cyclic-tag generations contributes exactly one digit to the meter. This is an equality for a reader starting on the first raw command and receiving every subsequent pop. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Track (machine)
open Weave (Machine State start middle stream slot)

theorem ignored (h : Nat) (p : Bool) (m : Meter) (w : Word) :
    parse h (slot p).val (true,m) (Weave.input w)=(true,m) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    cases p <;> cases b <;> exact ih

theorem begin_region (h : Nat) (p : Bool) (m : Meter) (w : Word) (g : w≠[]) :
    parse h (slot p).val (false,m) (Weave.input w)=(true,record h m p) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    rw [Weave.input,List.flatMap_cons,←Weave.input]
    have u := ignored h p (record h m p) w
    cases p <;> cases b <;> exact u

theorem silent (h : Nat) (p : Bool) (m : Meter) (t : Weave.Script) :
    parse h (slot p).val (false,m) (middle t)=(false,m) := by
  induction t generalizing p with
  | nil => rfl
  | cons b t ih =>
    rw [middle,List.flatMap_cons,←middle]
    cases b with
    | none => cases p <;> first | exact ih true | exact ih false
    | some b => cases p <;> cases b <;> first | exact ih true | exact ih false

theorem end_region (h : Nat) (p b : Bool) (m : Meter) (t : Weave.Script) :
    parse h (slot p).val (true,m) (middle (some b::t))=(false,m) := by
  rw [middle,List.flatMap_cons,←middle]
  cases p <;> cases b <;> first | exact silent _ true _ _ | exact silent _ false _ _

theorem middle_high (P w : Word) (p : Bool) (hp : P≠[]) (hw : w≠[]) :
    ∃b t,stream (machine P).compile (p,w)=some b::t := by
  obtain ⟨d,P,rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil hw
  cases p <;> cases b <;> exact ⟨_,_,rfl⟩

theorem cycle (h : Nat) (m : Meter) (P w : Word) (p : Bool) (hp : P≠[]) (hw : w≠[]) :
    watch h (start (machine P).compile (p,w)) (false,m)
      (Weave.cost (machine P).compile (p,w))=(false,record h m p) := by
  let c := (machine P).compile
  have a := parse_front h (q:=Weave.program c) rfl (start c (p,w)) (false,m)
    (Weave.input w) [] (List.append_nil _).symm
  change watch _ _ _ (Weave.input w).length=parse h (slot p).val _ _ at a
  rw [Weave.length,begin_region h p m w hw] at a
  obtain ⟨b,t,e⟩ := middle_high P w p hp hw
  rw [Weave.cost,watch_add,Weave.middleAt,a,e]
  have l := parse_front h (q:=Weave.program c) rfl
    (Weave.pivot c p (some b::t)) (true, record h m p)
    (middle (some b::t)) [] (List.append_nil _).symm
  exact l.trans (end_region h p b _ _)

end Rule30.DoubleRelay.Bobbin.Script.Latch
