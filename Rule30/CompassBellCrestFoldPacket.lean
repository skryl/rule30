import Rule30.CompassBellCrestFoldRegular

/-!
One packet can be changed independently in a reached record,
with every later record left intact. This is a separate test
of physical dependence and never part of the unedited run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile
open Difference (detector firstAt)
open Balance (block)

def write (x : Row) (b : Bool) : Row := fun i =>
  if -21330≤i ∧ i< -13050 then (block (!b)).testBit (i+21330).toNat else x i

variable {x : Row} {a b : Bool} {u : Letters}

theorem payload (a b : Bool) (i : Int) :
    Difference.board 1 [false,a,!b] i=
      if -21330≤i ∧ i< -13050 then (block (!b)).testBit (i+21330).toNat
      else Difference.board 1 [false,a,false] i := by
  have z := Difference.replace 1 [false,a] [] (!b) i
  dsimp only at z
  rw [Difference.encoded,Difference.encoded] at z
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at z
  rw [show Balance.position 1 3 3= -21330 by decide] at z
  rw [z,show (-21330:Int)+8280= -13050 by decide,show i- -21330=i+21330 by omega]

theorem plant (a b : Bool) (rs : List Restart.Job) (i : Int) :
    Restart.chain (job (a,b)::rs) i =
      write (Restart.chain (job (a,true)::rs)) b i := by
  rw [write,Restart.chain,Restart.chain]
  change (if i<Balance.launch 1 3+234 then
      Restart.plant 1 [false,a,!b] (Restart.width rs) (Restart.chain rs) i
      else (0x2100:Nat).testBit (i-3744).toNat) =
    if _ then _ else if i<Balance.launch 1 3+234 then
      Restart.plant 1 [false,a,false] (Restart.width rs) (Restart.chain rs) i
      else (0x2100:Nat).testBit (i-3744).toNat
  rw [show Balance.launch 1 3+234=3744 by decide]
  by_cases l : i<3744
  · rw [if_pos l,if_pos l,Restart.plant,Restart.plant]
    simp only [List.length_cons,List.length_nil]
    rw [show Difference.gate 1 3= -24018 by decide]
    by_cases h : i< -24018
    · rw [if_pos h,if_neg (by omega),if_pos h]
    rw [if_neg h,if_neg h,payload]
  rw [if_neg l,if_neg l,if_neg (by omega)]

theorem replace (p : Holds ((a,b)::u) x) (c : Bool) : Holds ((a,c)::u) (write x c) := by
  intro i hi
  have z := p i (by rw [radius] at hi ⊢;exact hi)
  change x i=Restart.chain (job (a,b)::jobs u) i at z
  rw [plant] at z
  change write x c i=Restart.chain (job (a,c)::jobs u) i
  rw [plant,write,write,z,write]
  split <;> rfl

theorem suppressed (p : Holds ((a,!a)::u) x) (e : Flat u) :
    firstAt x (delay a) ∧ ¬detector.eventually (write x a) := by
  refine ⟨pulse p,quiet (replace p a) ?_⟩
  intro z l
  rcases List.mem_cons.mp l with rfl|l
  · rfl
  exact e z l

theorem induced (p : Holds ((a,a)::u) x) (e : Flat u) :
    ¬detector.eventually x ∧ firstAt (write x (!a)) (delay a) := by
  refine ⟨quiet p ?_,pulse (replace p _)⟩
  intro z l
  rcases List.mem_cons.mp l with rfl|l
  · rfl
  exact e z l

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
