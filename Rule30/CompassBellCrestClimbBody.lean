import Rule30.CompassBellCrestClimbBook

/-!
A tape without delimiters cannot report. Otherwise its first and
last fragments share one test. The first part grows before the
last part reaches it again, giving the coefficients 5 and 2.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Rise (expand parity weight)

inductive Body where
  | plain (u : Word)
  | series (a : Word) (xs : List Word) (b : Word)

def tape : Body → Tape
  | .plain u => signs u
  | .series a xs b => closed a ++ interior xs b

def prepend : Letter → Body → Body
  | some x,.plain u => .plain (x::u)
  | some x,.series a xs b => .series (x::a) xs b
  | none,.plain u => .series [] [] u
  | none,.series a xs b => .series [] (a::xs) b

def parse : Tape → Body
  | [] => .plain []
  | x::u => prepend x (parse u)

theorem pre (x : Letter) (u : Body) : tape (prepend x u)=x::tape u := by
  cases x <;> cases u <;> try rfl
  rw [prepend,tape,cons];rfl

theorem parsed (u : Tape) : tape (parse u)=u := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [parse,pre,ih]

def exterior (p : Bool) (a b : Word) : Int := 5*weight a+p.toNat+2*weight b

def scores (p : Bool) : Body → List Int
  | .plain _ => []
  | .series a xs b => exterior p a b :: xs.map weight

theorem initialParity (p : Bool) (a b : Word) :
    exterior p a b%2=0 ↔ parity p a=false := by
  have g := Rise.odd p a
  unfold exterior
  cases e : parity p a <;> rw [e] at g <;> simp at * <;> omega

theorem across (p : Bool) (a b : Word) (e : parity p a=false) :
    exterior (parity false b) (expand p a) (expand false b)=update (exterior p a b) := by
  have h := Rise.transport p a
  have g := Rise.transport false b
  rw [e] at h
  simp only [Bool.toNat_false,Int.natCast_zero] at h g
  unfold exterior update
  omega

theorem length (p : Bool) (u : Body) :
    (markers (hits (phase p) (tape u))).length=(scores p u).length := by
  cases u with
  | plain w => exact congrArg List.length (walk p w).2.1
  | series a xs b =>
    have t := complete p a
    rw [tape,markerAppend,List.length_append,t.1,t.2.1,count,scores,
      List.length_cons,List.length_map,Nat.add_comm]

theorem admissible (p : Bool) (u : Body) :
    No (phase p) (tape u) ↔ Even (scores p u) := by
  cases u with
  | plain w => exact iff_of_true (safe _ _) (by simp [Even,scores])
  | series a xs b =>
    have t := complete p a
    rw [tape,noAppend,t.2.2.1,t.1,scores,evenCons,initialParity]
    by_cases h : parity p a=false
    · rw [h,valid]
    exact iff_of_false (fun e => h e.1) (fun e => h e.1)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
