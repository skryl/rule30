import Rule30.CompassBellCrestDial

/-!
Each source bit is a step up or down. A step writes two or
three copies of itself according to its direction and the
current parity. Only a trailing delimiter can mark. Every
nonempty silent body at least doubles on every pass.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target)

def token (b : Bool) : Word := [b,!b,false]
def last : Word := [false,false,true,false,false,false]
def body (w : Word) := w.flatMap token
def seed (w : Word) := body w ++ last
def copies (p b : Bool) := if p=b then 3 else 2
def write (p b : Bool) := body (List.replicate (copies p b) b)

def target : Target where
  prog := ⟨6,by decide,fun i =>
    match i.val with
    | 0 => write false true
    | 1 => write false false
    | 2 => last
    | 3 => write true true
    | 4 => write true false
    | _ => []⟩
  mark := ⟨5,by decide⟩
  width := 9
  expands := by decide
  fits := by decide

def phase (p : Bool) : target.Phase := if p then ⟨3,by decide⟩ else ⟨0,by decide⟩
def parity : Bool → Word → Bool
  | p,[] => p
  | p,_::w => parity (!p) w

def expand : Bool → Word → Word
  | _,[] => []
  | p,b::w => List.replicate (copies p b) b ++ expand (!p) w

def weight (w : Word) : Int := (w.count true:Int)-(w.count false:Int)

theorem size (w : Word) : (body w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (token b++body w).length=_
    rw [List.length_append,ih,List.length_cons,show (token b).length=3 from rfl]
    omega

theorem length (w : Word) : (seed w).length=3*w.length+6 := by
  rw [seed,List.length_append,size];rfl

theorem growth (p : Bool) (w : Word) :
    2*w.length≤(expand p w).length ∧ (expand p w).length≤3*w.length := by
  induction w generalizing p with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons b w ih =>
    have h := ih (!p)
    rw [expand,List.length_append,List.length_replicate,List.length_cons,copies]
    split <;> omega

theorem cons (b : Bool) (w : Word) :
    weight (b::w)=(if b then 1 else -1)+weight w := by
  cases b <;> simp [weight,List.count_cons] <;> omega

theorem odd (p : Bool) (w : Word) :
    (weight w + p.toNat)%2=(parity p w).toNat := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons b w ih =>
    rw [cons,parity,←ih]
    cases b <;> cases p <;> simp <;> omega

theorem transport (p : Bool) (w : Word) :
    2*weight (expand p w)=5*weight w+p.toNat-(parity p w).toNat := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons b w ih =>
    specialize ih (!p)
    cases b <;> cases p <;>
      simp only [expand,parity,copies,if_true,if_false,Bool.true_eq_false,
        Bool.false_eq_true,List.replicate_succ,List.replicate_zero,
        List.cons_append,List.nil_append,cons,Bool.not_true,Bool.not_false,
        Bool.toNat_true,Bool.toNat_false,Int.natCast_zero,Int.natCast_one] at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
