import Rule30.ForwardLoomBooksShape

/-! Arbitrarily interleaved U, D and E frames. The leading frame
is D or E and there is one final E frame. The program and all
fourteen slot positions are unchanged. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch added)
open Focus.Path (state live elapsed)

def tail (xs : Line) := xs++[none]
def line (xs : Line) (b : Bool) : Line := Duel.tag b::tail xs
def raw (xs : Line) (b : Bool) := inputs (line xs b)
def size (xs : Line) := 14*(xs.length+2)
def index (xs : Line) := size xs+3
def payload (xs : Line) (b : Bool) : Bits :=
  b::false::false::false::(stream (tail xs)++if b then [] else token (some false))

def recognize (w : Bits) : Token :=
  if w=frame (some true) then some true else
    if w=frame (some false) then some false else none

def extract : Nat → Bits → Line
  | 0,_ => []
  | n+1,w => recognize (w.take 14)::extract n (w.drop 14)

def decoder (w : Bits) := extract (w.length/14-2) (w.drop 14)

variable (xs : Line) (b : Bool)

theorem length : (raw xs b).length=size xs := by
  have h (w : Line) : (inputs w).length=14*w.length := by
    induction w with
    | nil => rfl
    | cons y ys ih =>
      have e : (frame y).length=14 := by
        cases y with
        | none => decide
        | some z => cases z <;> decide
      rw [show inputs (y::ys)=frame y++inputs ys from rfl,List.length_append,e,ih,
        List.length_cons];omega
  rw [raw,h]
  simp [size,line,tail,letters,Nat.add_assoc]

theorem split : raw xs b=frame (Duel.tag b)++inputs (tail xs) := rfl

theorem decoded : decoder (raw xs b)=xs := by
  have e : (frame (Duel.tag b)).length=14 := by cases b <;> decide
  rw [decoder,length,show size xs/14-2=xs.length by unfold size;omega,
    split,←e,List.drop_left]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (frame x).length=14 ∧ recognize (frame x)=x := by
      cases x with
      | none => decide
      | some z => cases z <;> decide
    rw [show inputs (tail (x::xs))=frame x++inputs (tail xs) from rfl,
      List.length_cons,extract,←h.1,List.take_left,List.drop_left,ih,h.2]

theorem flag : Duel.flag (raw xs b)=b := by
  have e : (frame (Duel.tag b)).length=14 := by cases b <;> decide
  rw [Duel.flag,split,←e,List.take_left]
  cases b <;> decide

theorem difference :
    launch 0 (raw xs true)=launch 0 (raw xs false)+Tuned.gap := by
  rw [split,split,added,added,show launch 0 (frame (Duel.tag true))=
      launch 0 (frame (Duel.tag false))+Tuned.gap by decide,←Nat.add_assoc]
  rfl

theorem writes :
    state program (raw xs b) (size xs)=atPhase 0 (stream (line xs b)) := by
  have a := (load (line xs b)).arrival []
  rw [List.append_nil,List.nil_append] at a
  rw [←length xs b]
  exact a

theorem generated :
    state program (raw xs b) (index xs)=atPhase 3 (payload xs b) := by
  rw [index,state,Focus.Path.plus]
  change At (state program (raw xs b) (size xs)) 3=_
  rw [writes]
  cases b
  · rfl
  simp only [payload,if_pos,List.append_nil]
  rfl

theorem valid : live program (raw xs b) (index xs) := by
  intro i l g
  have a (u : Nat) :
      iterateSource CTS.next (state program (raw xs b) i) u=
        state program (raw xs b) i := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [iterateSource,show CTS.next (state program (raw xs b) i)=_ by rw [CTS.next,g]]
      exact ih
  have f := generated xs b
  rw [state,show index xs=i+(index xs-i) by omega,Focus.Path.plus] at f
  change iterateSource CTS.next (state program (raw xs b) i) (index xs-i)=_ at f
  rw [a] at f
  rw [f] at g
  cases g

theorem prior : Couple.Path target (raw xs b) (index xs) := by
  intro i hi
  refine ⟨valid xs b i hi,?_⟩
  intro h
  by_cases e : i<size xs
  · have a := (load (line xs b)).alarm []
    rw [List.append_nil] at a
    rw [←length xs b] at e
    exact a.mpr ⟨i,e,h⟩
  have a := (Focus.Path.reaches (p:=program) (w:=raw xs b) (k:=i)
    (fun j l => valid xs b j (by omega))).1
  have r := congrArg Fin.val (a.symm.trans h.1)
  change (3*i)/3%14=3 at r
  dsimp [index,size] at hi e
  omega

theorem sampled : Mark (state program (raw xs b) (index xs)) ↔ b=true := by
  rw [generated]
  change (target.mark=target.mark ∧ some b=some true) ↔ _
  simp

theorem bookEq (x : Bits) (ys : Records) :
    line (body x ys) false=book ((false::x)::ys) := by
  rw [line,tail,closedBody]
  rfl

theorem source :
    Reaches (CTS.initial program (raw xs b)) ↔ charge xs≠0 ∨ b=true := by
  cases b
  · rw [raw,show CTS.initial _ _=atPhase 0 (inputs (line xs false)) from rfl,
        (load _).whole,false_or]
    obtain ⟨x,ys,rfl⟩ := all xs
    rw [bookEq,ne_eq,exact]
    simpa using signal ((false::x)::ys)
  apply iff_of_true _ (Or.inr rfl)
  exact ⟨index xs,(sampled xs true).mpr rfl⟩

end Rule30.SparseTag.Books
