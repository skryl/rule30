import Rule30.CopperQuartzTail

/-! A phase code for the binary Queue. A two-pop loader clears the initial residue. Among all 36 possible nonempty suffixes, exactly one has age divisible by 13. -/
namespace Rule30.Copper.Chime
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain train)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (w : Word)
def letter : Cell → Word
  | some false => [false,true,false,false,true,false,true,false,true,false,false,false]
  | some true  => [true,false,false,false,false,false,true,false,false,false,false,false]
  | none       => [false,true,false,true,true,true,false,true,true,false,false,false]

def spell : Tape → Word
  | [] => []
  | a::u => letter a++spell u

theorem join (u v : Tape) : spell (u++v)=spell u++spell v := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,spell,spell,ih,List.append_assoc]

theorem length (a : Cell) : (letter a).length=12 := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem size (u : Tape) : (spell u).length=12*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [spell,List.length_append,length,ih,List.length_cons];omega

theorem whole (a : Cell) : body (letter a)%13=0 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

theorem clear (u : Tape) : body (spell u)%13=0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [spell,Queue.Binary.appended,Nat.add_mod,Nat.mul_mod,whole,ih];simp

theorem suffix (w : Word) (u : Tape) : body (w++spell u)%13=body w%13 := by
  rw [Queue.Binary.appended,Nat.add_mod,Nat.mul_mod,clear];simp

theorem classify (a : Cell) (d : Nat) (l : d<12) :
    body ((letter a).drop d)%13=4 ↔ a=none ∧ d=6 := by
  have check : ∀ a : Option Bool, ∀ d : Fin 12,
      body ((letter a).drop d.val)%13=4 ↔ a=none ∧ d.val=6 := by
    intro a
    cases a with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  exact check a ⟨d,l⟩

def input (w : Word) := true::false::spell (plain w)
theorem boot : age 0 (input w)%13=0 := by
  have h : body (input w)%13=4 := suffix [true,false] (plain w)
  rw [age,Nat.pow_zero,Nat.one_mul];omega

theorem notZero (i : Nat) : 2^i%13≠0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ];omega

theorem product (u v : Nat) (h : u%13≠0) : (u*v)%13=0 ↔ v%13=0 := by
  have f : ∀ x y : Fin 13, x.val≠0 → ((x.val*y.val)%13=0 ↔ y.val=0) := by decide +kernel
  rw [Nat.mul_mod]
  exact f ⟨_,Nat.mod_lt u (by decide)⟩ ⟨_,Nat.mod_lt v (by decide)⟩ h

theorem phase (i : Nat) (v : Word) : age i v%13=0 ↔ body v%13=4 := by
  rw [age,product _ _ (notZero i)];omega

theorem precise (i : Nat) (a : Cell) (d : Nat) (l : d<12) (u : Tape) :
    age i ((letter a).drop d++spell u)%13=0 ↔ a=none ∧ d=6 := by
  rw [phase,suffix,classify a d l]

end Rule30.Copper.Chime
