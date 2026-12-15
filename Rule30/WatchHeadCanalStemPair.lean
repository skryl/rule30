import Rule30.WatchHeadCanalStemBatch

/-! A single appendant bit selects exhaustion or a generated
mark after arbitrarily many earlier unmarked commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)

def zeros := many (label false false)
def stretch (m : Nat) (u : Bool) : Word := label true u ++ (zeros m ++ [false])
def waitFor (m : Nat) := 4*m+7
def date (m : Nat) := 4*m+11
def padding (m : Nat) (u : Bool) := 4*m+if u then 1 else 3

theorem zerosLength (m : Nat) : zeros m=List.replicate (4*m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change label false false++zeros m=_
    rw [ih,Nat.mul_succ]
    rfl

theorem zerosTail (m : Nat) : zeros m++[false]=List.replicate (4*m+1) false := by
  rw [zerosLength]
  generalize 4*m=i
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,List.cons_append,ih];rfl

theorem asData (m : Nat) (u : Bool) : stretch m u=data u.toNat (padding m u) := by
  rw [stretch,zerosTail]
  cases u <;> rfl

variable (p : Nat)

theorem commonShape (m : Nat) (u : Bool) :
    Fast.shape (prog p (stretch m u))= [0,2*p+1,4*m+5,0] := by
  rw [shape,asData,size]
  cases u <;> simp [padding,Bool.toNat] <;> omega

theorem zeroBatch (v w : Word) (m : Nat) :
    Batch (onThree p v (zeros m++w)) (4*m) (onThree p v w) := by
  have e : many [] m=[] := by
    induction m with
    | zero => rfl
    | succ m ih => rw [many,ih];rfl
  simpa only [zeros,Bool.false_eq_true,if_false,e,List.append_nil] using
    multiple p v w false false m

theorem first (m : Nat) (u a : Bool) :
    let v := stretch m u
    Batch (source p v a false true) (waitFor m)
      (onThree p v (false::if u then v else [])) := by
  intro v
  have h : Batch (onThree p v v) 4
      (onThree p v ((zeros m++[false])++if u then v else [])) :=
    four p v _ true u
  rw [List.append_assoc] at h
  rw [show waitFor m=3+4+4*m by unfold waitFor;omega]
  exact ((start p v a).chain h).chain (zeroBatch p v _ m)

theorem once (v : Word) :
    Batch (onThree p v [false]) 1 (CTS.next (onThree p v [false])) := by
  refine ⟨rfl,?_⟩
  intro i h
  rw [show i=0 by omega]
  exact decode rfl

theorem lastFour (v w : Word) :
    Batch (onThree p v (false::false::true::false::true::w)) 4
      (onThree p v (true::(w++(true::pairs p)))) := by
  constructor
  · simp [iterateSource,CTS.next,prog,onThree,List.append_assoc] <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with k|k|k|k <;> rw [k] <;>
    apply decode <;> simp [view,iterateSource,CTS.next,prog,onThree,List.append_assoc] <;> decide

theorem exhausted (m : Nat) (a : Bool) :
    let v := stretch m false
    CTS.halted (current p v a false true (4*m+8)) ∧ ¬marked p v a false true := by
  intro v
  have h : Batch (source p v a false true) (4*m+8) (CTS.next (onThree p v [false])) :=
    (first p m false a).chain (once p v)
  refine ⟨?_,h.absent rfl⟩
  rw [current,h.endAt]
  rfl

theorem lateBatch (m : Nat) (a : Bool) :
    let v := stretch m true
    Batch (source p v a false true) (date m)
      (onThree p v (true::((zeros m++[false])++(true::pairs p)))) :=
  (first p m true a).chain (lastFour p _ _)

theorem late (m : Nat) (a : Bool) :
    let v := stretch m true
    (goal p v).marked (current p v a false true (date m)) ∧
    ∀ i<date m, ¬(goal p v).marked (current p v a false true i) :=
  (lateBatch p m a).found ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
