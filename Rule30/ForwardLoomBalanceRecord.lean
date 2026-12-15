import Rule30.ForwardLoomBalanceResult
import Rule30.CompassBellReflect

/-! Each U is four true tests. Each D is four false tests and
a physical turn. The latter implements the reflected signed update
on the running score. A final dash for each U balances the layout. -/
namespace Rule30.ForwardLoom.Balance
open Weave (Script score value points update trials)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (put rank)
open Scale (detector pin)

def instruction (b : Bool) : Script :=
  [some b,some b,some b,some b]++if b then [] else [none]

def scan (xs : List Bool) := xs.flatMap instruction
def footer (xs : List Bool) : Script := xs.flatMap fun b => if b then [none] else []
def record (xs : List Bool) : Script := some true::(scan xs++footer xs)
def signed (s : Bool) (z : Int) := if s then -z else z

theorem ledger (xs : List Bool) (s : Bool) (z : Int) :
    (score (scan xs) s:Int)-2*↑xs.length+2*signed s z=
      2*signed (value (scan xs) s) (xs.foldl put z) := by
  induction xs generalizing s z with
  | nil => simp [scan,score,value]
  | cons a xs ih =>
    rw [show scan (a::xs)=instruction a++scan xs from rfl,List.length_cons,List.foldl_cons]
    cases a
    · have f := ih (!s) (-1-z)
      cases s <;>
        simp only [instruction,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,
          score,value,points,update,signed,put,Bool.not_true,Bool.not_false,
          beq_self_eq_true,Bool.toNat_true,Bool.toNat_false,if_true] at * <;>
        simp at * <;> omega
    have f := ih s (z-1)
    cases s <;> simp [instruction,score,value,points,update,signed,put] at * <;> omega

theorem add (u v : Script) (s : Bool) :
    score (u++v) s=score u s+score v (value u s) := by
  induction u generalizing s with
  | nil => simp [score,value]
  | cons a u ih => rw [List.cons_append,score,score,value,ih,Nat.add_assoc]

theorem emptyFooter (xs : List Bool) (s : Bool) : score (footer xs) s=0 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [show footer (a::xs)=(if a then [none] else [])++footer xs from rfl]
    cases a <;> simp [score,update,points,ih]

theorem tally (xs : List Bool) (s : Bool) :
    (score (record xs) s:Int)-2*↑xs.length=
      ↑s.toNat+2*signed (value (scan xs) s) (rank (false::xs)) := by
  have z : rank (false::xs)=xs.foldl put 0 := rfl
  rw [record,score,update,add,emptyFooter,show points (some true) s=s.toNat by cases s <;> rfl,z]
  have f := ledger xs s 0
  rw [show signed s 0=0 by cases s <;> rfl] at f
  omega

theorem verdict (xs : List Bool) (s : Bool) :
    score (record xs) s≠2*xs.length ↔ rank (false::xs)≠0 ∨ s=true := by
  have f := tally xs s
  unfold signed at f
  cases s <;> simp at f ⊢ <;>
    split at f <;> omega

theorem shape (xs : List Bool) :
    trials (record xs)=4*xs.length+1 ∧ Scale.flips (record xs)=xs.length := by
  have e (u : Script) : trials u+Scale.flips u=u.length := by
    induction u with
    | nil => rfl
    | cons a u h => cases a <;> rw [trials,Scale.flips,List.length_cons] <;> omega
  have f (u v : Script) : Scale.flips (u++v)=Scale.flips u+Scale.flips v := by
    induction u with
    | nil => simp [Scale.flips]
    | cons a u h =>
      cases a <;> rw [List.cons_append,Scale.flips,Scale.flips,h] <;> omega
  have h : (scan xs).length+(footer xs).length=5*xs.length ∧
      Scale.flips (scan xs)+Scale.flips (footer xs)=xs.length := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a xs ih =>
      rw [show scan (a::xs)=instruction a++scan xs from rfl,
        show footer (a::xs)=(if a then [none] else [])++footer xs from rfl,
        List.length_append,List.length_append,f,f,List.length_cons]
      cases a <;> simp [instruction,Scale.flips] <;> omega
  have z := e (record xs)
  rw [record,Scale.flips,f,List.length_cons,List.length_append] at z
  rw [record,Scale.flips,f]
  omega

def install (xs : List Bool) (s : Bool) :=
  board (Scale.source (pin (record xs)) s) (record xs) (2*xs.length)

theorem detects (xs : List Bool) (s : Bool) :
    detector.eventually (install xs s) ↔ rank (false::xs)≠0 ∨ s=true := by
  rw [install,result,Scale.source,if_pos rfl,verdict]

theorem singleton (xs : List Bool) (i : Int) :
    install xs false i≠install xs true i ↔ i=pin (record xs) := by
  by_cases h : i<pin (record xs)
  · rw [install,install,below _ (Scale.source (pin (record xs)) true) _ _ h]
    simp [Int.ne_of_lt h]
  rw [install,install,above _ _ _ (by omega),above _ _ _ (by omega),Scale.source,Scale.source]
  by_cases e : i=pin (record xs) <;> simp [e]

end Rule30.ForwardLoom.Balance
