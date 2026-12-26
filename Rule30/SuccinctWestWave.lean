import Rule30.SuccinctWestWaveCheck

/-! Exact drift by one site west after eight ticks forces a spatial
period of 65 or 67. No initial spatial periodicity is assumed.
This concerns the entire row, not the western half of a controller. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 2800000

def Drifts (x : Row) := ∀i : Int,run x 8 i=x (i+1)
def Window (x : Row) (o : Int) (z j : Nat) :=
  ∀i<16,bit side z i j=x (o+↑i)
def Periodic (x : Row) (p : Int) := ∀i : Int,x i=x (i-p)

variable {x : Row} {o : Int} {z j : Nat}

theorem initial (x : Row) (o : Int) :
    Window x o (states 0) (word x o 16) := by
  have h : word x o 16<side := pack_lt _ _
  intro i a
  rw [states,bankBit _ h _ _ a,stripe _ _ _ a h,takeWord _ _ _ _ a]

/-- Inserting a zero at the left flips the corner of the cone
exactly when the missing cell was high. -/
theorem edge (h : Window x o z j) (l : j<side) (t i : Nat) (b : i+2*t<17) :
    bit side (cone z t) i j=
      ((if i=0 then x (o-1) else false) ^^ run x t (o-1+↑i+↑t)) := by
  induction t generalizing i with
  | zero =>
    rw [cone,Rule30.run]
    by_cases a : i=0
    · subst i
      rw [join_left l (by decide)]
      simp [bit]
    rw [join_right (by omega),h _ (by omega),if_neg a,
      show o-1+↑i+↑(0:Nat)=o+↑(i-1:Nat) by omega]
    simp
  | succ t ih =>
    rw [cone,update_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      Rule30.run,Rule30.step,if_neg (show i+1≠0 by omega),if_neg (show i+2≠0 by omega),
      show o-1+↑i+↑(t+1:Nat)-1=o-1+↑i+↑t by omega,
      show o-1+↑(i+1:Nat)+↑t=o-1+↑i+↑(t+1:Nat) by omega,
      show o-1+↑(i+2:Nat)+↑t=o-1+↑i+↑(t+1:Nat)+1 by omega]
    simp [localRule,Bool.xor_assoc]

theorem prepend (d : Drifts x) (h : Window x o z j) (l : j<side) :
    Window x (o-1) (back z) j := by
  intro i a
  rw [back,join_left l a]
  by_cases q : i=0
  · subst i
    rw [join_left l (by decide)]
    have e := edge h l 8 0 (by decide)
    rw [d,show o-1+↑(0:Nat)+↑(8:Nat)+1=o+↑(8:Nat) by omega,←h 8 (by decide)] at e
    simp only [bit,Nat.mul_zero,Nat.zero_add] at e
    simp only [bit,Nat.mul_zero,Nat.zero_add,Nat.testBit_xor,Nat.testBit_shiftRight,e]
    simp [Bool.xor_assoc]
  rw [join_right (by omega),h _ (by omega),show o-1+↑i=o+↑(i-1:Nat) by omega]

theorem shift (d : Drifts x) (h : Window x o (states 0) j) (l : j<side) (n : Nat) :
    Window x (o-↑n) (states n) j := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [states,show o-↑(n+1:Nat)=o-↑n-1 by omega]
    exact prepend d ih l

theorem earlier (d : Drifts x) (o p : Int)
    (e : ∀i : Nat,i<16 → x (o+↑i)=x (o-p+↑i)) :
    ∀i≤o,x i=x (i-p) := by
  intro i a
  have h := initial x o
  have g : Window x (o-p) (states 0) (word x o 16) := fun n r => (h n r).trans (e n r)
  have l : word x o 16<side := pack_lt _ _
  have b := shift d h l (o-i).toNat 0 (by decide)
  have c := shift d g l (o-i).toNat 0 (by decide)
  rw [show o-↑(o-i).toNat+↑(0:Nat)=i by omega] at b
  rw [show o-p-↑(o-i).toNat+↑(0:Nat)=i-p by omega] at c
  exact b.symm.trans c

theorem western (d : Drifts x) (o : Int) :
    (∀i≤o,x i=x (i-65)) ∨ (∀i≤o,x i=x (i-67)) := by
  have h := initial x (o+33)
  have l : word x (o+33) 16<side := pack_lt _ _
  have b := shift d h l 33
  rw [show o+33-↑(33:Nat)=o by omega] at b
  rcases classify _ l with p|p
  · have c := shift d h l 98
    rw [show o+33-↑(98:Nat)=o-65 by omega] at c
    exact .inl (earlier d o 65 fun i a => (b i a).symm.trans ((p i a).trans (c i a)))
  have c := shift d h l 100
  rw [show o+33-↑(100:Nat)=o-67 by omega] at c
  exact .inr (earlier d o 67 fun i a => (b i a).symm.trans ((p i a).trans (c i a)))

theorem periods (d : Drifts x) : Periodic x 65 ∨ Periodic x 67 := by
  by_cases p : Periodic x 65
  · exact .inl p
  unfold Periodic at p
  obtain ⟨i,l⟩ := Classical.not_forall.mp p
  right
  intro j
  rcases western d (max i j) with h|h
  · exact False.elim (l (h i (by omega)))
  exact h j (by omega)

end Rule30.Succinct.West.Wave
