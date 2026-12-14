import Rule30.WatchHeadEmitterGrowth

/-!
Unbounded growth on one unedited physical orbit, with alternating
local holding and flipping of a lower target and a copy of the
selector at ever deeper right-moving rays.
-/
namespace Rule30.HeadEmitter.Growth
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

def start (n : Nat) := (encoding demo frontBit).row (word n)
def duration (n k : Nat) := elapsed false (plan n) (k+1) true (rest n k)
def time (n : Nat) : Nat → Nat
  | 0 => elapsed false (plan n) 0 false (pile n 0)
  | k+1 => time n k+duration n k

theorem initialEvent (n : Nat) : eventAt (start n) (time n 0)=true := by
  rw [start,input]
  exact (unique false (plan n) 0 false (pile n 0) _).mpr rfl

theorem register (n k : Nat) :
    after (start n) (time n k)=state false (plan n) (k+1) (pile n k) := by
  induction k with
  | zero =>
    rw [start,input]
    change after (state false (plan n) 0 (false::pile n 0)) _=_
    rw [time,transition]
    have h : output false (plan n) 0 (false::pile n 0)=[] := rfl
    rw [h,List.append_nil]
  | succ k ih =>
    rw [time,plus,ih,duration]
    change after (state false (plan n) (k+1) (true::rest n k)) _=_
    rw [transition]
    exact congrArg (state false (plan n) (k+1+1)) (increase n k)

theorem command (n k : Nat) (t : Nat) :
    eventAt (after (start n) (time n k)) t=true ↔ t=duration n k := by
  rw [register]
  exact unique false (plan n) (k+1) true (rest n k) t

theorem later (n k : Nat) : time n k<time n (k+1) := by
  have h := (command n k _).mpr rfl
  rw [register] at h
  have e := (progress _ _ _ _ h).1
  rw [time]
  omega

theorem forever (n k : Nat) :
    let x := after (start n) (time n k)
    let y := frame x (wait (flag k))
    let r := target (HeadRom.launch (k+1) (pile n k)) (flag k)
    First x (wait (flag k)) ∧ holds y (-8)=flag k ∧
      select y=flag k ∧ y r=true ∧ frame y 1 r=flag k ∧ r< -↑k := by
  dsimp only
  rw [register]
  have h : First (state false (plan n) (k+1) (pile n k)) (wait (flag k)) :=
    (arrival ..).mpr (congrArg wait (decision n k).symm)
  have g := gates false (plan n) (k+1) (pile n k) h
  rw [decision] at g
  dsimp only at g
  obtain ⟨a,b,z,o,u,_,d,_⟩ := g
  have low : 5*(k+1)<HeadRom.scale (k+1) := Nat.lt_two_pow_self
  have l : HeadRom.scale (k+1)≤HeadRom.launch (k+1) (pile n k) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Bool.false_xor] at o
  refine ⟨h,?_,o,b,z.trans o,by omega⟩
  rw [d,u]
  simp

theorem grows (n m : Nat) : ∃ k,m<(pile n k).length ∧ m<time n k := by
  have e (i : Nat) : i≤time n i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := later n i;omega
  refine ⟨2*m+2,?_,?_⟩
  · rw [size];omega
  have := e (2*m+2);omega

theorem switches (n : Nat) (b : Bool) :
    (∃ t,trial (fun x => x 12) ((encoding demo frontBit).row (b::pile n 0)) t=true) ↔
      b=true := by
  rw [criterion]
  change b=true ∨ true∉b::true::rest n 0 ↔ _
  simp

end Rule30.HeadEmitter.Growth
