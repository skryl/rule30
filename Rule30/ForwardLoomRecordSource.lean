import Rule30.ForwardLoomRecordCode

/-! Arbitrarily interleaved U and D frames. The leading frame
is D or E and there is one final E frame. The program and all
fourteen slot positions are unchanged. -/
namespace Rule30.SparseTag.Record
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch added)
open Focus.Path (state live elapsed)

def line (xs : Bits) (b : Bool) : Line := Duel.tag b::closed xs
def raw (xs : Bits) (b : Bool) := inputs (line xs b)
def size (xs : Bits) := 14*(xs.length+2)
def index (xs : Bits) := size xs+3
def payload (xs : Bits) (b : Bool) : Bits :=
  b::false::false::false::(stream (closed xs)++if b then [] else token (some false))

def extract : Nat → Bits → Bits
  | 0,_ => []
  | n+1,w => decide (w.take 14=frame (some true))::extract n (w.drop 14)

def decoder (w : Bits) := extract (w.length/14-2) (w.drop 14)

variable (xs : Bits) (b : Bool)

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
  simp [size,line,closed,letters,Nat.add_assoc]

theorem split : raw xs b=frame (Duel.tag b)++inputs (closed xs) := rfl

theorem decoded : decoder (raw xs b)=xs := by
  have e : (frame (Duel.tag b)).length=14 := by cases b <;> decide
  rw [decoder,length,show size xs/14-2=xs.length by unfold size;omega,
    split,←e,List.drop_left]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have l : (frame (some x)).length=14 := by cases x <;> decide
    rw [show inputs (closed (x::xs))=frame (some x)++inputs (closed xs) from rfl,
      List.length_cons,extract,←l,List.take_left,List.drop_left,ih]
    cases x <;> rfl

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

theorem source :
    Reaches (CTS.initial program (raw xs b)) ↔ rank (false::xs)≠0 ∨ b=true := by
  cases b
  · rw [raw,show CTS.initial _ _=atPhase 0 (inputs (line xs false)) from rfl,
        (load _).whole,false_or]
    have f := signal [false::xs]
    rw [show book [false::xs]=line xs false by simp [book,line,Duel.tag,closed,letters]] at f
    rw [←show Live 0 (line xs false)=Reaches (atPhase 0 (stream (line xs false))) from rfl,f]
    simp [zero]
  apply iff_of_true _ (Or.inr rfl)
  exact ⟨index xs,(sampled xs true).mpr rfl⟩

end Rule30.SparseTag.Record
