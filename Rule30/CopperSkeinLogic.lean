import Rule30.CopperSkeinArm

/-! The live operand is A for a one and B for a zero. After comparison B records a first 01 mismatch. Both failure states force rejection through every subsequent instruction. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open Weft (Script digits)
open ForwardLoom.Bobbin.Fifo.Lace (Pairs)

def store (a : Bool) : Command
  | .first => pin a
  | _ => .third

def test (b : Bool) : Command
  | .first => if b then .first else .third
  | .second => if b then .second else .first
  | .third => .third

def drive (k b : Bool) := if k then test b else store b
def script : Bool → List Bool → Script
  | _,[] => []
  | t,a::u => drive t a::script (!t) u

def commands (u : Pairs) := script false (digits u)
def start (u : Pairs) := board (commands u) .first

theorem size (t : Bool) (u : List Bool) : (script t u).length=u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons x xs ih => rw [script,List.length_cons,List.length_cons,ih]

theorem width (u : Pairs) : (commands u).length=2*u.length := by
  rw [commands,size,Weft.digitsSize]

theorem wires (t : Bool) (u : List Bool) (k : Nat) :
    (script t u)[k]?=u[k]?.map (drive (t ^^ decide (k%2=1))) := by
  induction u generalizing t k with
  | nil => simp [script]
  | cons a u ih =>
    rw [script]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih]
      congr 2
      by_cases b : k%2=1
      · simp [b,show (k+1)%2≠1 by omega]
      simp [b,show (k+1)%2=1 by omega]

def encoding := code (fun u => padded 0 (script false u)) (fun _ => .first)

theorem literal (i : Int) (u v : List Bool) (l : u.length=v.length)
    (h : u[Weft.owner u.length i]?=v[Weft.owner u.length i]?) :
    encoding.row u i=encoding.row v i := by
  rw [encoding,encoded,encoded]
  apply Weft.isolated
  · rw [size,size,l]
  rw [wires,wires,size,h]

def pick (u : List Bool) : Row := fun i =>
  let a := u[Weft.owner u.length i]?.getD false
  encoding.row (List.replicate u.length a) i

theorem masks (u : Pairs) : pick (digits u)=start u := by
  have g : pick (digits u)=encoding.row (digits u) := by
    generalize digits u=w
    funext i
    symm
    apply literal
    · simp
    by_cases h : Weft.owner w.length i<w.length
    · simp [List.getElem?_eq_getElem h,List.getElem?_replicate,h]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_replicate,h]
  rw [g,encoding,encoded]
  rfl

theorem pair (a b : Bool) (u : Pairs) :
    commands ((a,b)::u)=store a::test b::commands u := rfl

theorem append (u v : Pairs) : commands (u++v)=commands u++commands v := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [List.cons_append,pair,pair,ih,List.cons_append,List.cons_append]

theorem passes (u : Pairs) (q : State) :
    (commands u).foldl applyTo q=.first ↔ q=.first ∧ Weft.agree u=true := by
  induction u generalizing q with
  | nil => simp [commands,digits,script,Weft.agree]
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [pair,List.foldl_cons,List.foldl_cons,ih,Weft.agree]
    cases q <;> cases a <;> cases b <;> cases Weft.agree u <;> decide

end Rule30.Copper.Skein
