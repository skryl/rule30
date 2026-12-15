import Rule30.ForwardLoomLiftPass

/-! Inserting d layers before the paired input moves every
subsequent event by a known source-command offset. -/
namespace Rule30.SparseTag.Lift
open Depth (Walk)
open Books (payload)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)

variable (d : Nat) (xs : Line) (b : Bool)

def raw := inputs (raise d (Books.line xs b))
def size := 14*(2^d*(xs.length+2))
def command (r : Nat) := size d xs+(size d xs-size r xs)
def joint := command d xs 0
def index := joint d xs+3
def address := Duel.address (joint d xs)

theorem widthIn (u : Line) : (inputs u).length=14*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : (frame a).length=14 := by
      cases a with
      | none => decide
      | some c => cases c <;> decide
    rw [show inputs (a::u)=frame a++inputs u from rfl,List.length_append,h,ih,List.length_cons]
    omega

theorem spaceSize : (raise d (Books.line xs b)).length=2^d*(xs.length+2) := by
  rw [width]
  simp [Books.line,Books.tail,Nat.add_assoc]

theorem length : (raw d xs b).length=size d xs := by rw [raw,widthIn,spaceSize,size]

theorem pass (r : Nat) (l : r≤d) :
    Walk (CTS.initial program (raw d xs b)) (command d xs r) (stage (Books.line xs b) r) := by
  have a := Depth.Walk.pass (load (raise d (Books.line xs b)))
  have h := a.compose (contact (Books.line xs b) d r l)
  rw [delay,Nat.mul_sub,←raw,length,spaceSize,spaceSize] at h
  exact h

theorem arrived : Walk (CTS.initial program (raw d xs b)) (joint d xs)
    (atPhase 0 (token (Duel.tag b)++stream (Books.tail xs))) :=
  pass d xs b 0 (by omega)

theorem complete : Walk (CTS.initial program (raw d xs b)) (index d xs)
    (atPhase 3 (payload xs b)) := by
  apply (arrived d xs b).compose
  constructor
  · cases b
    · rfl
    simp only [payload,if_pos,List.append_nil]
    rfl
  intro j l z
  have a := congrArg Fin.val z.1
  have q : j=3 := by
    rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl <;> cases b <;> exact a
  omega

theorem generated :
    state program (raw d xs b) (index d xs)=atPhase 3 (payload xs b) := (complete d xs b).1

theorem path : Couple.Path target (raw d xs b) (index d xs) :=
  fun j h => ⟨(complete d xs b).live (by cases b <;> simp [atPhase,payload]) j h,
    (complete d xs b).2 j h⟩

theorem marked : Mark (state program (raw d xs b) (index d xs)) ↔ b=true := by
  rw [generated]
  change (target.mark=target.mark ∧ some b=some true) ↔ _
  simp

theorem source :
    Reaches (CTS.initial program (raw d xs b)) ↔ Books.charge xs≠0 ∨ b=true := by
  have a := Depth.Walk.pass (load (Books.line xs b))
  rw [reach (arrived d xs b),←Books.source]
  exact (reach a).symm

end Rule30.SparseTag.Lift
