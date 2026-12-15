import Rule30.ForwardLoomDepthLaunch

/-! The gap in launch ranks grows with the delayed symbol's
position. Both rows use the same phase and raw strobe period. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Focus.Path (seed elapsed)
open Duel (tag copies unit)

def gap (m : Nat) := 2^(42*m)*Tuned.gap
def sense (m : Nat) := Duel.sense (joint m)
def adjust (m : Nat) := (seed program).align (address m+1)
  (launch (address m) [true]) (gap m) (2^(address m-42*m-3)) (sense m)
def shift (m : Nat) := adjust m+gap m
def basis (m : Nat) := Focus.age (seed program) (shift m)
def age (m : Nat) := launch (address m) (payload m true)-launch 0 (raw m m true)

variable (m : Nat)

theorem difference (n : Nat) :
    launch 0 (raw m n true)=launch 0 (raw m n false)+gap m := by
  have f : inputs (group m)=copies unit m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (unit++·) ih
  have l : (inputs (group m)).length=14*m := by
    rw [f,ForwardLoom.Weights.sizeCopies];rfl
  have h (b : Bool) : raw m n b=inputs (group m)++(frame (tag b)++inputs (arm n true)) := by
    simp [raw,line,arm,inputs]
  have g (w : Bits) :
      digit (frame (tag true)++w)=digit (frame (tag false)++w)+Tuned.gap := by
    rw [concatenate,concatenate,show (frame (tag true)).length=(frame (tag false)).length from rfl,
      show digit (frame (tag true))=digit (frame (tag false))+Tuned.gap by decide]
    omega
  rw [h,h,added,added,g,gap,Rotor.Front.Pair.Compass.Queue.limit,l,
    show 0+3*(14*m)=42*m by omega,Nat.mul_add]
  omega

theorem both :
    let c := seed program
    let a := address m
    c.row (adjust m+launch a [true]) (c.tap (a+1))=(!sense m) ∧
    c.row (shift m+launch a [true]) (c.tap (a+1))=sense m := by
  have e : 42*m+4+(address m-42*m-3)=address m+1 := by
    have := (lower m).2
    unfold address index
    omega
  have d : gap m*2^(address m-42*m-3)=2^(address m+1)*134217727 := by
    rw [gap,show Tuned.gap=2^4*134217727 by decide,←Nat.mul_assoc,←Nat.pow_add,
      Nat.mul_right_comm,←Nat.pow_add,e]
  exact (seed program).pair _ _ _ _ _ _ d (by decide)

theorem ageEq : age m=elapsed program (raw m m true) (index m) := by
  rw [elapsed,generated];rfl

theorem arrival : launch 0 (raw m m true)+age m=launch (address m) (payload m true) := by
  have h := (Focus.Path.reaches (p:=program) (path m true).live).2
  rw [generated] at h
  rw [ageEq]
  exact h

private theorem offset (N u d z j : Nat) (w : Bits)
    (a : u+d+z=launch (Duel.address N) (true::w))
    (h : let c := seed program
         let k := Duel.address N
         c.row (j+launch k [true]) (c.tap (k+1))=(!Duel.sense N) ∧
         c.row (j+d+launch k [true]) (c.tap (k+1))=Duel.sense N) :
    let c := Focus.age (seed program) (j+d)
    let p := c.tap (Duel.address N+1)
    c.row (u+z) p=(!Duel.sense N) ∧ c.row (u+d+z) p=Duel.sense N := by
  dsimp only
  rw [Focus.aged,Focus.aged,Focus.location,
    show j+d+(u+z)=j+(u+d+z) by omega,a,Tuned.level N j w,Tuned.level N (j+d) w]
  exact h

theorem phase :
    let c := basis m
    let p := c.tap (address m+1)
    c.row (launch 0 (raw m m false)+age m) p=(!sense m) ∧
    c.row (launch 0 (raw m m true)+age m) p=sense m := by
  have h := arrival m
  rw [difference] at h ⊢
  dsimp only [basis,shift,sense]
  rw [show address m=Duel.address (joint m) from rfl]
  have b := both m
  rw [show address m=Duel.address (joint m) from rfl,shift,sense] at b
  rw [show address m=Duel.address (joint m) from rfl,payload] at h
  exact offset (joint m) (launch 0 (raw m m false)) (gap m) (age m) (adjust m)
    (false::false::false::(rest m++if true then [] else token (some false))) h b

end Rule30.SparseTag.Depth
