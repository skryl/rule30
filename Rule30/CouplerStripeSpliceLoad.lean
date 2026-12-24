import Rule30.BobbinLogicTailPrimeEpochSwitchStripLaunch

/-! The last cell of this countdown trailer is the result of
another operation. There is no restriction on either following cell. -/
namespace Rule30.WriteChain.Splice
open Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Launch (copies block0 west0)

def tip (b : Bool) (v : Word) : Word :=
  false::false::true::false::true::false::true::true::false::true::false::false::false::b::(v++[true])

def arm (m : Nat) (b : Bool) (v : Word) := west0 (copies block0 (2*m) (tip b v))

def four (v : Word) := raw true (raw false (raw true (raw false v)))
def reply (b : Bool) (v : Word) := (four (tip b v)).drop 10

private theorem advanceBlocks (n : Nat) (b : Bool) (v : Word) :
    four (copies block0 n (tip b v))=zeros (6*n) (four (tip b v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := copies block0 n (tip b v)
    have h : four (block0 a)=zeros 6 (four a) := by
      unfold a
      cases n <;> rfl
    rw [copies,h]
    unfold a
    rw [ih,Nat.mul_succ]
    rfl

private theorem sum (m n : Nat) (v : Word) :
    zeros m (zeros n v)=zeros (n+m) v := by
  induction m with
  | zero => rfl
  | succ m ih => rw [zeros,ih,←Nat.add_assoc,zeros]

def steps (m : Nat) := 3*m+1

theorem start (m : Nat) (b : Bool) (v : Word) :
    evolve (arm m b v) 4=stock (steps m) b (reply b v) := by
  have a : evolve (arm m b v) 4=four (copies block0 (2*m) (tip b v)) := by
    unfold arm
    cases 2*m <;> rfl
  have h : four (tip b v)=stock 1 b (reply b v) := by
    cases b <;> rfl
  rw [a,advanceBlocks,h,stock,sum,show 4*1+2+6*(2*m)=4*(steps m)+2 by unfold steps;omega]
  rfl

theorem stamped (m : Nat) (b : Bool) (v : Word) : Root (arm m b v) := by
  have g (x : Bool) : Final x (v++[true]) := by
    induction v generalizing x with
    | nil => rfl
    | cons a v ih => exact ih a
  have h (n : Nat) : Final false (copies block0 n (tip b v)) := by
    induction n with
    | zero => exact g b
    | succ n ih => exact ih
  refine ⟨rfl,h (2*m),⟨alternating,by decide,?_,Or.inr ?_⟩,Or.inr ?_⟩
  · intro i l
    exact (started _).1 i (by omega)
  · rw [firstTen]
    simp [packed,atBit,arm,west0]
  rw [arm]
  cases 2*m <;> simp [seed,step,atBit,west0,copies,block0,tip,localRule]

end Rule30.WriteChain.Splice
