import Rule30.ForwardLoomCadenceHistory

/-! At least 32^k distinct positive contacts, locations and first
loss dates at a single length. One pair of blocks carries five
free bits. The fifth selects which of the two blocks writes V. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat (breaks)
open Rotor.Front.Pair.Compass.Queue.Fast (comparison)

def digit (z : Nat) := decide (z%2=1)
def left (z : Nat) := (digit z,digit (z/2),digit (z/16))
def right (z : Nat) := (digit (z/4),digit (z/8),!digit (z/16))
def names : Nat → Nat → Flags
  | 0,_ => []
  | k+1,z => left z::right z::names k (z/32)

def key (a b : Bool × Bool × Bool) :=
  a.1.toNat+2*a.2.1.toNat+4*b.1.toNat+8*b.2.1.toNat+16*a.2.2.toNat
def decode : Flags → Nat
  | a::b::r => key a b+32*decode r
  | _ => 0

theorem valueOf (z : Nat) : (digit z).toNat=z%2 := by
  by_cases h : z%2=1
  · simp [digit,h,Bool.toNat]
  simp [digit,show z%2=0 by omega,Bool.toNat]

theorem decodeKey (z : Nat) : key (left z) (right z)=z%32 := by
  simp only [key,left,right,valueOf]
  omega

theorem decoded (k z : Nat) (l : z<32^k) : decode (names k z)=z := by
  induction k generalizing z with
  | zero => rw [Nat.pow_zero] at l;change 0=z;omega
  | succ k ih =>
    rw [Nat.pow_succ] at l
    rw [names,decode,decodeKey,ih _ (by omega),Nat.mod_add_div]

theorem counts (k z : Nat) : (names k z).length=2*k ∧ writes (names k z)=k := by
  induction k generalizing z with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (z/32)
    rw [names,List.length_cons,List.length_cons,a,writes,writes,b]
    simp only [left,right]
    cases digit (z/16) <;> simp [Bool.toNat] <;> omega

theorem named (n z : Nat) : valid n (names (n+1) z) := counts ..

variable (n : Nat) {s r : Flags}

theorem elapsedDiff (e : s≠r) : elapsed n (pad s)≠elapsed n (pad r) := by
  intro a
  have h := Nat.eq_of_mul_eq_mul_left (positive n) a
  apply e
  apply injective
  apply (comparison 0 (pad s) (pad r)).mp
  unfold delay at h
  rw [h]

theorem distinct (h : valid n s) (g : valid n r) (e : s≠r) :
    ticks n (pad s)≠ticks n (pad r) ∧ pin n (pad s)≠pin n (pad r) ∧
    report n (pad s)≠report n (pad r) := by
  have a := elapsedDiff n e
  have b := sum n (width h)
  have c := sum n (width g)
  have f := shape n _ (width h)
  have d := shape n _ (width g)
  omega

def name (n : Nat) (i : Fin (32^(n+1))) := names (n+1) i.val

theorem many (i : Fin (32^(n+1))) :
    (full n (name n i)).length=size n ∧
    breaks (code.row (full n (name n i))) (report n (pad (name n i))) ∧
    ∀j : Fin (32^(n+1)),i≠j →
      ticks n (pad (name n i))≠ticks n (pad (name n j)) ∧
      pin n (pad (name n i))≠pin n (pad (name n j)) ∧
      report n (pad (name n i))≠report n (pad (name n j)) := by
  refine ⟨lengthIn n (named n _) (Nat.le_refl _),broken n (named n _),?_⟩
  intro j h
  apply distinct n (named n _) (named n _)
  intro b
  have a := congrArg decode b
  rw [decoded _ _ i.isLt,decoded _ _ j.isLt] at a
  exact h (Fin.ext a)

end Rule30.ForwardLoom.Cadence
