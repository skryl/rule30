import Rule30.CompassBellCrestGridActive

/-!
Literal tape parsing. Three tallies on disjoint offsets recover
the clock and the two operands independently. Every tape at a
given size has the same length, even on negative instances.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Pulse (Word)

theorem padding (j : Nat) (u : Slots) :
    pair (List.replicate j none++u)=pair u++copies N j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [List.replicate_succ,List.cons_append,pair,ih,repeatEnd,List.append_assoc]

theorem slabPair (h m : Nat) (b : Bool) (u : Slots) :
    pair (slab h m b++u)=copies (symbol b) m++pair u++
      (copies N (2^h-m)++copies (mirror b) m) := by
  have k (i : Nat) (v : Slots) : pair (List.replicate i (some b)++v)=
      copies (symbol b) i++pair v++copies (mirror b) i := by
    induction i with
    | zero => simp [copies]
    | succ i ih =>
      rw [List.replicate_succ,List.cons_append,pair,ih,repeatEnd (mirror b),copies]
      simp only [List.append_assoc]
  rw [slab,List.append_assoc,k,padding]
  simp only [List.append_assoc]

theorem unroll (a : Input) :
    pair a.data=copies U a.m++(copies D a.n++(copies N (2^a.h-a.n)++copies V a.n))++
      (copies N (2^a.h-a.m)++copies W a.m) := by
  rw [Input.data,slabPair,←List.append_nil (slab a.h a.n false),slabPair]
  simp only [symbol,mirror,if_true,Bool.false_eq_true,if_false,pair,List.append_nil]

theorem silentTokens (k : Nat) (w u : Word) (p : ∀ v,groups (w++v)=groups v) :
    groups (copies w k++u)=groups u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,List.append_assoc,p,ih]

theorem readSeed (a : Input) : groups a.seed=List.replicate (3^a.h) 0++
    (List.replicate a.m 2++List.replicate a.n 3) := by
  have n (k : Nat) (u : Word) := silentTokens k N u (fun _ => rfl)
  have v (k : Nat) (u : Word) := silentTokens k V u (fun _ => rfl)
  have w (k : Nat) (u : Word) := silentTokens k W u (fun _ => rfl)
  simp only [Input.seed,tape,unroll,List.append_assoc,groupsC,groupsU,groupsD,groupsG,n,v,w]
  have z : groups (body [true])=[] := rfl
  rw [z,List.append_nil]

def leftCount (w : Word) := (groups w).count 2
def rightCount (w : Word) := (groups w).count 3

theorem leftCorrect (a : Input) : leftCount a.seed=a.m := by
  rw [leftCount,readSeed];simp [List.count_replicate]

theorem rightCorrect (a : Input) : rightCount a.seed=a.n := by
  rw [rightCount,readSeed];simp [List.count_replicate]

theorem heightCorrect (a : Input) : height a.seed=a.h := by
  rw [height,readSeed];simp [List.count_replicate,depthPow]

theorem size (a : Input) : a.seed.length=36*(3^a.h+2*2^a.h+1) := by
  rw [Input.seed,tapeLength,a.span];rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
