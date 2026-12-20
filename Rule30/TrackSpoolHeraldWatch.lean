import Rule30.TrackSpoolHerald

/-! A four-state monitor of the ordinary cyclic-tag command stream.
On zeros do nothing. On ones wait for three consecutive active
instructions from the classes {2,3,6,7}, {4,5}, {4}, respectively.
The fourth state is an absorbing report. No generation boundary,
queue length, counter value or timestamp is an input to the monitor. -/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2100000

inductive Mode where
  | clear | armed | first | hit
  deriving Repr, DecidableEq

open Mode

def tick (s : Mode) (i : Nat) : Mode :=
  if s=hit then hit
  else if i%4≥2 then armed
  else if i<4 then clear
  else if s=armed then first
  else if s=first ∧ i=4 then hit else clear

variable {p : CTS.Program}

def watch (s : Mode) (x : CTS.Config p) : Nat → Mode
  | 0 => s
  | n+1 => watch (if x.tape.head?=some true then tick s x.phase.val else s)
      (CTS.next x) n

def scan (s : Mode) (i : Code.Position p) : Word → Mode
  | [] => s
  | b::u => scan (if b then tick s i.val else s) (Code.shift i 1) u

def Rings (s : Mode) (x : CTS.Config p) := ∃n,watch s x n=hit

theorem hold (x : CTS.Config p) (n : Nat) : watch hit x n=hit := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [watch,show tick hit x.phase.val=hit from rfl,ite_self,ih]

theorem add (s : Mode) (x : CTS.Config p) (m n : Nat) :
    watch s x (m+n)=watch (watch s x m) (iterateSource CTS.next x m) n := by
  induction m generalizing s x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,watch,watch.eq_2,iterateSource,ih]

theorem later {s : Mode} {x : CTS.Config p} {m n : Nat} (l : m≤n)
    (h : watch s x m=hit) : watch s x n=hit := by
  rw [←Nat.add_sub_of_le l,add,h,hold]

theorem shift (s : Mode) (x : CTS.Config p) (k : Nat) :
    Rings s x ↔ Rings (watch s x k) (iterateSource CTS.next x k) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,by rw [←add];exact later (by omega) h⟩
  rintro ⟨n,h⟩
  exact ⟨k+n,by rwa [add]⟩

theorem opening (s : Mode) (i : Code.Position p) (u v : Word) :
    watch s (⟨i,u++v⟩ : CTS.Config p) u.length=scan s i u := by
  induction u generalizing s i v with
  | nil => rfl
  | cons b u ih =>
    rw [List.length_cons,List.cons_append,watch,scan]
    cases b
    · exact ih _ _ _
    change watch (tick s i.val) (⟨Code.shift i 1,(u++v)++p.rules i⟩ : CTS.Config p)
      u.length=_
    rw [List.append_assoc];exact ih _ _ _

theorem pass (s : Mode) (x : CTS.Config p) :
    watch s x x.tape.length=scan s x.phase x.tape := by
  obtain ⟨i,w⟩ := x
  exact (show _ from by simpa only [List.append_nil] using opening s i w [])

theorem concat (s : Mode) (i : Code.Position p) (u v : Word) :
    scan s i (u++v)=scan (scan s i u) (Code.shift i u.length) v := by
  induction u generalizing s i with
  | nil => rw [List.nil_append,List.length_nil,Code.zero];rfl
  | cons b u ih =>
    rw [List.cons_append,scan,scan.eq_2,List.length_cons,ih,Code.add,Nat.add_comm 1]

variable (c : Weave.Table)

def X (s : Mode) (p : Bool) : Word → Mode
  | [] => s
  | b::bs => X (tick s ((Weave.slot p).val+b.toNat)) p bs

theorem letter (s : Mode) (p b : Bool) :
    scan (p:=Weave.program c) s (Weave.slot p) (Weave.letter b)=
      tick s ((Weave.slot p).val+b.toNat) := by
  cases p <;> cases b <;> rfl

theorem inputScan (s : Mode) (p : Bool) (w : Word) :
    scan (p:=Weave.program c) s (Weave.slot p) (Weave.input w)=X s p w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input,concat,letter,
      show (Weave.letter b).length=8*1 by cases b <;> rfl,Weave.fixed,ih,X]

theorem keep (s : Mode) (p : Bool) (t : Weave.Script) (h : s=hit ∨ s=armed) :
    scan (p:=Weave.program c) s (Weave.slot p) (Weave.middle t)=s := by
  induction t generalizing p with
  | nil => rfl
  | cons a t ih =>
    rw [Weave.middle,List.flatMap_cons,←Weave.middle,concat]
    cases a
    · have e : Code.shift (p:=Weave.program c) (Weave.slot p) (Weave.record none).length=
          Weave.slot (!p) := by
          apply Fin.ext;change ((Weave.slot p).val+4)%8=(Weave.slot (!p)).val;cases p <;> decide
      rw [e];exact ih _
    next b =>
      have e : scan (p:=Weave.program c) s (Weave.slot p) (Weave.record (some b))=s := by
        rcases h with rfl|rfl <;> cases p <;> cases b <;> simp [scan,Weave.record,Weave.letter,Weave.slot,Code.shift,Weave.program,tick] <;> decide +kernel
      rw [e,show (Weave.record (some b)).length=8*1 by cases b <;> rfl,Weave.fixed]
      exact ih _

theorem arm (s : Mode) (p b : Bool) (t : Weave.Script) :
    scan (p:=Weave.program c) s (Weave.slot p) (Weave.middle (some b::t))=
      if s=hit then hit else armed := by
  have e : scan (p:=Weave.program c) s (Weave.slot p) (Weave.record (some b))=
      if s=hit then hit else armed := by cases s <;> cases p <;> cases b <;> simp [scan,Weave.record,Weave.letter,Weave.slot,Code.shift,Weave.program,tick] <;> decide +kernel
  rw [Weave.middle,List.flatMap_cons,←Weave.middle,concat,e,
    show (Weave.record (some b)).length=8*1 by cases b <;> rfl,Weave.fixed]
  exact keep _ _ _ _ (by split <;> simp)

end Rule30.TrackSpool.Herald
