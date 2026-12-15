import Rule30.CompassBellCrestGridPaceRegular

/-!
A list of independent Grid calculations in one binary cyclic tag
queue. Repeating each stage 43 times aligns the comparison spacing
with the physical 129-cycle transport without an inert suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

def unit (h r d : Nat) := 36*(3^r+2*2^h+2^d)
def tile (a : Input) (r d : Nat) := tape r (walk d a.data) (expand d [true])
def line (us : List Input) (r d : Nat) := us.flatMap (fun a => copies (tile a r d) 43)
def Uniform (us : List Input) (h : Nat) := ∀ a∈us,a.h=h

theorem progress (d : Nat) (u : Slots) : walk (d+1) u=half false (walk d u) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih => rw [walk,ih,←walk]

theorem constant (d : Nat) (u : Slots) : (walk d u).length=u.length := by
  induction d with
  | zero => rfl
  | succ d ih => rw [progress,length,ih]

theorem rise (d : Nat) (v : Word) : expand (d+1) v=grow (expand d v) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => rw [expand,ih,←expand]

theorem tileSize (a : Input) (r d : Nat) : (tile a r d).length=unit a.h r d := by
  rw [tile,tapeLength,constant,a.span,expanded];simp [unit]

theorem repeated {u v : Word} (e : Block start start u v) (k : Nat) :
    Block start start (copies u k) (copies v k) := by
  induction k with
  | zero => exact stay _
  | succ k ih => exact e.append ih

theorem moving (us : List Input) (r d : Nat) :
    Block start start (line us (r+1) d) (line us r (d+1)) := by
  induction us with
  | nil => exact stay _
  | cons a us ih =>
    have e : Block start start (tile a (r+1) d) (tile a r (d+1)) := by
      rw [tile,tile,progress,rise]
      exact moves ..
    exact (repeated e 43).append ih

variable {us : List Input} {h : Nat}

theorem size (e : Uniform us h) (r d : Nat) :
    (line us r d).length=us.length*43*unit h r d := by
  induction us with
  | nil => simp [line]
  | cons a us ih =>
    have l := e a (by simp)
    specialize ih (fun b hb => e _ (by simp [hb]))
    change (copies (tile a r d) 43++line us r d).length=_
    rw [List.length_append,ih,Split.size,tileSize,l,List.length_cons,
      Nat.succ_mul us.length 43,Nat.add_mul,Nat.add_comm]

theorem reduce (e : Uniform us h) (r d : Nat) :
    Trip (line us r d) (us.length*43*(cap r (2*2^h) (2^d)-15)) (line us 0 (r+d)) := by
  induction r generalizing d with
  | zero =>
    rw [cap,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ⟨rfl,fun _ l => by omega⟩
  | succ r ih =>
    have s := trip (moving us r d)
    rw [size e] at s
    have z := s.join (ih (d+1))
    rw [Nat.pow_succ',show r+(d+1)=r+1+d by omega] at z
    have q := (capBound r (2*2^h) (2*2^d)).1
    rw [cap,show ∀ k,k+cap r (2*2^h) (2*2^d)-15=
      k+(cap r (2*2^h) (2*2^d)-15) from fun _ => by omega,Nat.mul_add]
    exact z

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
