import Rule30.DoubleRelayBobbinTrackTypes

/-! The six selector lanes have disjoint addresses on the active alphabet, except for the intended odd/before overlap at the very same letter. The left and right residual slot counts are uniformly bounded. -/
namespace Rule30.DoubleRelay.Bobbin.Track

set_option Elab.async false

inductive Lane where
  | even | odd | before | after | stop | rest
  deriving DecidableEq, Repr

namespace Lane

def stride (l : Lane) (B : Nat) := match l with
  | .even | .odd => 8*B
  | .before | .after => 16*B
  | .stop | .rest => 2*B

def offset (l : Lane) (B : Nat) := match l with
  | .even => 4*B
  | .odd => 0
  | .before => 8*B
  | .after => 6*B
  | .stop => B
  | .rest => B/2

def addr (l : Lane) (B a : Nat) :=
  (l.offset B + l.stride B - a % l.stride B) % l.stride B

variable {B a i L : Nat}

theorem positive (l : Lane) (hB : 2≤B) : 0<l.stride B := by
  cases l <;> simp only [stride] <;> omega

theorem bound (l : Lane) (hB : 2≤B) : l.offset B<l.stride B := by
  cases l <;> simp only [stride,offset] <;> omega

theorem inside (l : Lane) (ha : a<B/2) : a<l.stride B := by
  cases l <;> simp only [stride] <;> omega

theorem addr_lt (l : Lane) (hB : 2≤B) (a : Nat) : l.addr B a<l.stride B :=
  Nat.mod_lt _ (l.positive hB)

theorem position (l : Lane) (hB : 2≤B) (ha : a<B/2)
    (h : i%l.stride B=l.addr B a) : ∃k,i+a=l.offset B+k*l.stride B := by
  have h₁ := l.inside ha
  have h₂ := l.bound hB
  have d := Nat.mod_add_div i (l.stride B)
  rw [Nat.mul_comm (l.stride B)] at d
  rw [addr,Nat.mod_eq_of_lt h₁] at h
  by_cases c : a≤l.offset B
  · rw [show l.offset B+l.stride B-a=(l.offset B-a)+l.stride B by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (show l.offset B-a<l.stride B by omega)] at h
    exact ⟨i/l.stride B,by omega⟩
  rw [Nat.mod_eq_of_lt (show l.offset B+l.stride B-a<l.stride B by omega)] at h
  exact ⟨i/l.stride B+1,by rw [Nat.succ_mul];omega⟩

theorem leftSlots (l : Lane) (hB : 2≤B) (ha : a<B/2) :
    (a+l.stride B-1-l.offset B)/l.stride B≤1 := by
  rw [Nat.div_le_iff_le_mul (l.positive hB),Nat.one_mul]
  have := l.inside ha
  omega

theorem rightSlots (l : Lane) (hB : 2≤B) (_ha : a<B/2)
    (_lo : 16*B≤L) (hi : L≤20*B) (hs : l≠.stop) (hr : l≠.rest) :
    (L-a+l.stride B-1-l.addr B a)/l.stride B≤3 := by
  rw [Nat.div_le_iff_le_mul (l.positive hB)]
  have : 8*B≤l.stride B := by cases l <;> simp_all [stride] <;> omega
  omega

private def factor : Lane → Nat
  | .even | .odd => 8
  | .before | .after => 16
  | .stop | .rest => 2

private def base : Lane → Nat
  | .even => 4
  | .odd => 0
  | .before => 8
  | .after => 6
  | .stop => 1
  | .rest => 0

private def residue (l : Lane) (B : Nat) := if l=.rest then B/2 else 0

private theorem scale (l : Lane) (B k : Nat) :
    l.offset B+k*l.stride B=(l.base+k*l.factor)*B+l.residue B := by
  cases l <;> simp [offset,stride,base,factor,residue,Nat.add_mul,Nat.mul_assoc,
    Nat.add_comm]

end Lane

private theorem separate {A C B a b u v i : Nat} (ha : a<B/2) (hb : b<B/2)
    (hu : u≤B/2) (hv : v≤B/2)
    (h : i+a=A*B+u) (k : i+b=C*B+v) : A=C := by
  rcases Nat.lt_trichotomy A C with e|e|e
  · have d := Nat.mul_le_mul_right B (show A+1≤C from e)
    rw [Nat.succ_mul] at d
    omega
  · exact e
  have d := Nat.mul_le_mul_right B (show C+1≤A from e)
  rw [Nat.succ_mul] at d
  omega

theorem address {l r : Lane} {B a b i : Nat} (hB : 2≤B)
    (ha : a<B/2) (hb : b<B/2)
    (hl : i%l.stride B=l.addr B a) (hr : i%r.stride B=r.addr B b) :
    a=b ∧ (l=r ∨ (l=.odd ∧ r=.before) ∨ (l=.before ∧ r=.odd)) := by
  obtain ⟨m,x⟩ := l.position hB ha hl
  obtain ⟨n,y⟩ := r.position hB hb hr
  rw [Lane.scale] at x y
  have le (s : Lane) : s.residue B≤B/2 := by simp [Lane.residue];split <;> omega
  have d := separate ha hb (le _) (le _) x y
  rw [d] at x
  have g : l.residue B=r.residue B := by
    unfold Lane.residue
    split <;> split <;> simp_all [Lane.residue] <;> omega
  rw [g] at x
  refine ⟨by omega,?_⟩
  clear x y hl hr
  cases l <;> cases r <;> simp_all [Lane.factor,Lane.base,Lane.residue] <;> omega

end Rule30.DoubleRelay.Bobbin.Track
