import Rule30.DoubleRelayBobbinTrackPulseSlotTail

/-! Compile the western cells in one sweep over packed temporal columns.
Each turn leaves one fewer certified time bit, enough through the
entire finite patch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

def sample (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => sample f n ||| (f n).toNat <<< n

theorem bit (f : Nat → Bool) (n i : Nat) :
    (sample f n).testBit i=(decide (i<n) && f i) := by
  induction n with
  | zero => simp [sample]
  | succ n ih =>
    rw [sample,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    by_cases e : i=n
    · subst i
      cases f n <;> simp
    by_cases l : i<n
    · simp [Nat.not_le_of_lt l,l,show i<n+1 by omega]
    have p := Nat.testBit_lt_two_pow (show (f n).toNat<2^(i-n) from
      Nat.lt_of_lt_of_le (by cases f n <;> decide : (f n).toNat<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [p,l,show ¬i<n+1 by omega]

def turn (v : Nat × Nat) := ((v.1 >>> 1) ^^^ (v.1 ||| v.2),v.1)

def outward (v : Nat × Nat) : Nat → List Bool
  | 0 => []
  | k+1 => v.1.testBit 0 :: outward (turn v) k

def bits (p : Plan) (k : Nat) := outward (sample p.clock k,0) k

theorem count (v : Nat × Nat) (k : Nat) : (outward v k).length=k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [outward,List.length_cons,ih]

def fit (p : Plan) (v : Nat × Nat) (k d : Nat) :=
  ∀i,i<k → v.1.testBit i=p.west d i ∧
    v.2.testBit i=(if d=0 then false else p.west (d-1) i)

variable {p : Plan} {v : Nat × Nat} {k d : Nat}

theorem advanceFit (g : fit p v (k+1) d) : fit p (turn v) k (d+1) := by
  intro i l
  have e := g i (by omega)
  have a := g (i+1) (by omega)
  unfold turn
  dsimp only
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm 1,
    e.1,e.2,a.1,if_neg (by omega : d+1≠0),Nat.add_sub_cancel]
  cases d with
  | zero => exact ⟨rfl,rfl⟩
  | succ j => rw [if_neg (by omega),Nat.add_sub_cancel]; exact ⟨rfl,rfl⟩

theorem atDepth (g : fit p v k d) (i : Nat) (l : i<k) :
    (outward v k)[i]?=some (p.west (d+i) 0) := by
  induction k generalizing i v d with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [outward,(g 0 (by omega)).1]
    | succ i =>
      rw [outward,List.getElem?_cons_succ,ih (advanceFit g) i (by omega),
        show d+1+i=d+(i+1) by omega]

theorem get (p : Plan) (k i : Nat) (l : i<k) :
    (bits p k)[i]?=some (p.west i 0) := by
  have h : fit p (sample p.clock k,0) k 0 := by
    intro j e
    simp [bit,e,Plan.west]
  simpa [bits] using atDepth h i l

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
