import Rule30.DoubleRelayBobbinWeaveModel

/-! A two-generation compiler into eight ordinary cyclic-tag
phases. Full-width records have length eight. The four zero bits
of a switch emit nothing and toggle the half of the table being
read. Neither phase nor tape length is reset between generations. -/
namespace Rule30.DoubleRelay.Bobbin.Weave
open HiddenTile.Ivy.Fifo (Word)
open Code (shift emit pass)
set_option Elab.async false

def letter : Bool → Word
  | false => [true,false,false,false,false,false,false,false]
  | true  => [false,true,false,false,false,false,false,false]

def record : Option Bool → Word
  | none => [false,false,false,false]
  | some false => [false,false,true,false,false,false,false,false]
  | some true  => [false,false,false,true,false,false,false,false]

def input (u : Word) := u.flatMap letter
def middle (t : Script) := t.flatMap record
def slot (p : Bool) : Fin 8 := if p then 4 else 0

def program (c : Table) : CTS.Program := ⟨8,by decide,fun i =>
  match i.val with
  | 0 => middle (c.write false false)
  | 1 => middle (c.write false true)
  | 2 => input (c.read false false)
  | 3 => input (c.read false true)
  | 4 => middle (c.write true false)
  | 5 => middle (c.write true true)
  | 6 => input (c.read true false)
  | _ => input (c.read true true)⟩

def start (c : Table) (s : State) : CTS.Config (program c) := ⟨slot s.1,input s.2⟩
def pivot (c : Table) (p : Bool) (t : Script) : CTS.Config (program c) := ⟨slot p,middle t⟩
def Stops (c : Table) (s : State) := Halts CTS.next CTS.halted (start c s)

theorem length (u : Word) : (input u).length=8*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [input,List.flatMap_cons,List.length_append,←input,ih,
      show (letter b).length=8 by cases b <;> rfl,List.length_cons]
    omega

theorem empty (u : Word) : input u=[] ↔ u=[] := by
  rw [←List.length_eq_zero_iff,←List.length_eq_zero_iff (l:=u),length]
  omega

theorem cost_middle (t : Script) :
    (middle t).length=4*t.length+4*(t.filterMap id).length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [middle,List.flatMap_cons,List.length_append,←middle,ih,List.length_cons]
    cases a with
    | none => simp [record];omega
    | some b => cases b <;> simp [record] <;> omega

theorem at_letter (c : Table) (p a : Bool) :
    emit (p:=program c) (slot p) (letter a)=middle (c.write p a) := by
  cases p <;> cases a <;> exact List.append_nil _

theorem at_record (c : Table) (q b : Bool) :
    emit (p:=program c) (slot q) (record (some b))=input (c.read q b) := by
  cases q <;> cases b <;> exact List.append_nil _

theorem fixed (c : Table) (q : Bool) (n : Nat) :
    shift (p:=program c) (slot q) (8*n)=slot q := by
  apply Fin.ext
  change ((slot q).val+8*n)%8=(slot q).val
  omega

theorem written (c : Table) (p : Bool) (u : Word) :
    emit (p:=program c) (slot p) (input u)=middle (u.flatMap (c.write p)) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [input,List.flatMap_cons,←input,Eight.emit.append,at_letter,
      show (letter b).length=8*1 by cases b <;> rfl,fixed,ih,List.flatMap_cons]
    exact (List.flatMap_append).symm

theorem first (c : Table) (s : State) :
    pass (start c s)=pivot c s.1 (s.2.flatMap (c.write s.1)) := by
  change (⟨shift (p:=program c) (slot s.1) (input s.2).length,
    emit (p:=program c) (slot s.1) (input s.2)⟩ : CTS.Config (program c))=_
  rw [length,fixed,written]
  rfl

theorem scanned (c : Table) (q : Bool) (t : Script) :
    shift (p:=program c) (slot q) (middle t).length=slot (scan c q t).1 ∧
    emit (p:=program c) (slot q) (middle t)=input (scan c q t).2 := by
  induction t generalizing q with
  | nil => exact ⟨Code.zero _,rfl⟩
  | cons z t ih =>
    rw [middle,List.flatMap_cons,←middle,List.length_append,←Code.add,Eight.emit.append]
    cases z with
    | none =>
      rw [show shift (p:=program c) (slot q) (record none).length=slot (!q) by
          apply Fin.ext;change ((slot q).val+4)%8=(slot (!q)).val;cases q <;> decide,show emit (p:=program c) (slot q) (record none)=[] by rfl,List.nil_append]
      exact ih _
    | some b =>
      rw [show (record (some b)).length=8*1 by cases b <;> rfl,fixed,at_record,
        (ih q).1,(ih q).2,scan]
      exact ⟨rfl,List.flatMap_append.symm⟩

theorem second (c : Table) (q : Bool) (t : Script) :
    pass (pivot c q t)=start c (scan c q t) := by
  change (⟨shift (p:=program c) (slot q) (middle t).length,emit (p:=program c) (slot q) (middle t)⟩ : CTS.Config (program c))=_
  rw [(scanned c q t).1,(scanned c q t).2]
  rfl

end Rule30.DoubleRelay.Bobbin.Weave
