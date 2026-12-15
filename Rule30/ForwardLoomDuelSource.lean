import Rule30.ForwardLoomDuelCode
import Rule30.SparseTagLanguage
import Rule30.SparseTagDeadline

/-! The source produces a D/E choice, then U^(m+1) D U^n E.
A generated E marks immediately. D contributes to an unbounded
comparison of the two independent blocks. -/
namespace Rule30.SparseTag.Duel
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live)

def tag (b : Bool) : Token := if b then none else some false
def terms (m n : Nat) := body (m+1) n
def line (m n : Nat) (b : Bool) : Line := tag b::closed (terms m n)
def raw (m n : Nat) (b : Bool) := inputs (line m n b)
def size (m n : Nat) := 14*(m+n+4)
def index (m n : Nat) := size m n+3
def payload (m n : Nat) (b : Bool) : Bits :=
  b::false::false::false::(stream (closed (terms m n))++if b then [] else token (some false))

variable (m n : Nat) (b : Bool)

theorem length : (raw m n b).length=size m n := by
  have h (xs : Line) : (inputs xs).length=14*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e : (frame x).length=14 := by
        cases x with
        | none => decide
        | some c => cases c <;> decide
      rw [show inputs (x::xs)=frame x++inputs xs from rfl,List.length_append,e,ih,
        List.length_cons];omega
  rw [raw,h]
  simp only [line,closed,letters,terms,body,units,size,List.length_cons,
    List.length_append,List.length_map,List.length_replicate,List.length_nil]
  omega

theorem writes :
    state program (raw m n b) (size m n)=atPhase 0 (stream (line m n b)) := by
  have a := (load (line m n b)).arrival []
  rw [List.append_nil,List.nil_append] at a
  rw [←length m n b]
  exact a

theorem generated :
    state program (raw m n b) (index m n)=atPhase 3 (payload m n b) := by
  rw [index,state,Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.plus]
  change At (state program (raw m n b) (size m n)) 3=_
  rw [writes]
  cases b
  · rfl
  simp only [payload,if_pos,List.append_nil]
  rfl

theorem valid : live program (raw m n b) (index m n) := by
  intro i l g
  have a (u : Nat) :
      iterateSource CTS.next (state program (raw m n b) i) u=
        state program (raw m n b) i := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [iterateSource,show CTS.next (state program (raw m n b) i)=_ by rw [CTS.next,g]]
      exact ih
  have f := generated m n b
  rw [state,show index m n=i+(index m n-i) by omega,Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path.plus] at f
  change iterateSource CTS.next (state program (raw m n b) i) (index m n-i)=_ at f
  rw [a] at f
  rw [f] at g
  cases g

theorem value : rank (false::terms m n)=(m:Int)-n := by
  rw [rank,List.foldl_cons,terms,body,List.foldl_append,drop,List.foldl_cons,drop]
  simp [put]
  omega

theorem source : Reaches (CTS.initial program (raw m n b)) ↔ m≠n ∨ b=true := by
  cases b
  · rw [raw,show CTS.initial _ _=atPhase 0 (inputs (line m n false)) from rfl,
        (load _).whole,false_or]
    have f := signal [false::terms m n]
    rw [show book [false::terms m n]=line m n false by
      simp [book,line,tag,closed,letters]] at f
    rw [←show Live 0 (line m n false)=Reaches (atPhase 0 (stream (line m n false))) from rfl,f]
    simp [zero,value]
    omega
  apply iff_of_true _ (Or.inr rfl)
  refine ⟨index m n,?_⟩
  change Mark (state program (raw m n true) (index m n))
  rw [generated]
  exact ⟨rfl,rfl⟩

end Rule30.SparseTag.Duel
