import Rule30.CyclicScanEightModel

/-! An eight-phase cyclic tag program implements the entire relay with no controller. One-hot eight-bit records carry the letters, and four zeros carry a toggle. Both the phase and the complete queue are accounted for. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

def letter : Bool → Cell → Word
  | false,(false,false) => [true,false,false,false,false,false,false,false]
  | false,(false,true) => [false,true,false,false,false,false,false,false]
  | true,(false,false) => [false,false,true,false,false,false,false,false]
  | true,(false,true) => [false,false,false,true,false,false,false,false]
  | false,(true,false) => [false,false,false,false,true,false,false,false]
  | false,(true,true) => [false,false,false,false,false,true,false,false]
  | true,(true,false) => [false,false,false,false,false,false,true,false]
  | true,(true,true) => [false,false,false,false,false,false,false,true]

def record (b : Bool) : Option Cell → Word
  | none => [false,false,false,false]
  | some z => letter b z

def tape (b : Bool) (u : Script) := u.flatMap (record b)
def input (b : Bool) (s : State) := tape b (pack s)

def rule (m : Machine) (b : Bool) (z : Cell) := tape (!b) (issue (m b) z)

def program (m : Machine) : CTS.Program := ⟨8,by decide,fun i =>
  match i.val with
    | 0 => rule m false (false,false)
    | 1 => rule m false (false,true)
    | 2 => rule m true (false,false)
    | 3 => rule m true (false,true)
    | 4 => rule m false (true,false)
    | 5 => rule m false (true,true)
    | 6 => rule m true (true,false)
    | _ => rule m true (true,true)⟩

def phase (p : Bool) : Fin 8 := if p then 4 else 0

def actual (m : Machine) (b p : Bool) (u : Script) : CTS.Config (program m) :=
  ⟨phase p,tape b u⟩

def start (m : Machine) (b : Bool) (s : State) := actual m b false (pack s)

theorem fixed (m : Machine) (p : Bool) (n : Nat) :
    shift (p:=program m) (phase p) (8*n)=phase p := by
  apply Fin.ext
  change ((phase p).val+8*n)%8=(phase p).val
  omega

theorem letterWidth (b : Bool) (z : Cell) : (record b (some z)).length=8*1 := by
  rcases z with ⟨x,y⟩
  cases b <;> cases x <;> cases y <;> rfl

theorem spent (b : Bool) (w : Tape) : (tape b (w.map some)).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [List.map_cons,tape,List.flatMap_cons,List.length_append,letterWidth,←tape,ih,
      List.length_cons]
    omega

theorem width (b : Bool) (s : State) :
    (input b s).length=8*s.2.length+(if s.1 then 4 else 0) := by
  rw [input,pack,tape,List.flatMap_append,List.length_append,←tape,spent]
  cases s with
  | mk q w => cases q <;> rfl

theorem noBlank (b : Bool) (u : Script) : tape b u=[] ↔ u=[] := by
  cases u with
  | nil => simp [tape]
  | cons z u =>
    rw [tape,List.flatMap_cons,List.append_eq_nil_iff]
    have h : record b z≠[] := by
      cases z with
      | none => intro e; cases e
      | some z => exact List.ne_nil_of_length_pos (by rw [letterWidth]; decide)
    simp [h]

set_option maxHeartbeats 2000000 in
theorem contact (m : Machine) (b p : Bool) (z : Cell) :
    emit (p:=program m) (phase p) (record b (some z))=rule m b (mask p z) := by
  rcases z with ⟨x,y⟩
  cases x with
  | false =>
    cases b <;> cases p <;> cases y <;> exact List.append_nil _
  | true =>
    have e : record b (some (true,y))=record b none ++ (letter b (false,y)).take 4 :=
      by cases b <;> cases y <;> rfl
    have h : shift (p:=program m) (phase p) (record b none).length=phase (!p) := by
      apply Fin.ext
      change ((phase p).val+4)%8=(phase (!p)).val
      cases p <;> decide
    rw [e,Eight.emit.append,h,
      show emit (p:=program m) (phase p) (record b none)=[] by rfl,List.nil_append]
    cases b <;> cases p <;> cases y <;> exact List.append_nil _

theorem crossing (m : Machine) (b p : Bool) (u : Script) :
    shift (p:=program m) (phase p) (tape b u).length=phase (scan p u).1 ∧
    emit (p:=program m) (phase p) (tape b u)=tape (!b) (relay (m b) (scan p u).2) := by
  induction u generalizing p with
  | nil => exact ⟨Code.zero _,rfl⟩
  | cons a u ih =>
    rw [tape,List.flatMap_cons,←tape,List.length_append,←Code.add,Eight.emit.append]
    cases a with
    | none =>
      have h : shift (p:=program m) (phase p) (record b none).length=phase (!p) := by
        apply Fin.ext
        change ((phase p).val+4)%8=(phase (!p)).val
        cases p <;> decide
      rw [h,show emit (p:=program m) (phase p) (record b none)=[] by rfl,List.nil_append]
      exact ih _
    | some z =>
      rw [letterWidth,fixed,contact,(ih p).1,(ih p).2,scan]
      refine ⟨rfl,?_⟩
      dsimp only
      rw [relay,relay,List.flatMap_cons,rule,tape,tape,tape,List.flatMap_append]

theorem generated (m : Machine) (b p : Bool) (u : Script) :
    pass (actual m b p u)=actual m (!b) (scan p u).1 (relay (m b) (scan p u).2) := by
  change (⟨shift (p:=program m) (phase p) (tape b u).length,
    emit (p:=program m) (phase p) (tape b u)⟩ : CTS.Config (program m))=_
  rw [(crossing m b p u).1,(crossing m b p u).2]
  rfl

end Rule30.CyclicScan.Coupled
