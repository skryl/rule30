import Rule30.BobbinLogicPendulumBank

/-! A genuine feedback sweep. A multiple of five continues with
no auxiliary symbols. The other four cases leave the new quotient
bank in front of a residual tail and change the cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
open Branch (jump sec)
open Action (rep)
open Energy (threes mass)
set_option Elab.async false

theorem batch.tag (t : Nat) : ∃r,batch t=r++Tap.tag := by
  have p : modulus t-1+1=modulus t :=
    Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<5))
  have h := (periodic t (modulus t-1)).mpr (by rw [p];exact Nat.dvd_refl _)
  obtain ⟨r,e⟩ := suffix _ _ h
  rw [(reference t).2] at e
  exact ⟨_,e⟩

theorem batch.active (t : Nat) : 0<threes (batch t) := by
  obtain ⟨r,e⟩ := batch.tag t
  rw [e,Energy.threes.join]
  exact Nat.add_pos_right _ (by decide)

theorem load (n t m : Nat) (e : n+1=modulus t*m) :
    m≤threes (turns (state n) t).ones ∧
    (offset t=0 → m*5≤threes (turns (state n) t).ones) := by
  rw [bank _ _ _ e]
  change m≤threes (rep (batch t) m) ∧ (offset t=0 → m*5≤threes (rep (batch t) m))
  rw [Radix.times _ _ threes rfl Energy.threes.join]
  have a := batch.active t
  have b := Nat.mul_le_mul_left m a
  rw [Nat.mul_one] at b
  refine ⟨b,?_⟩
  intro h
  have p := (Energy.threes.cursor (batch t)).trans ((batch.shift t).trans h)
  exact Nat.mul_le_mul_left m (Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero (congrArg Fin.val p)))

theorem add (t n q : Nat) (d : Digit) (a : offset t≠0) (e : n+1=modulus t*(5*q+d.val)) :
    turns (state n) (t+1)=
      ⟨3+d*offset t,rep (batch (t+1)) q++sec (rep (batch t) d.val) 3⟩ := by
  have g := Radix.divided (⟨3,[],batch t,[]⟩) q d
  rw [turns,bank _ _ _ e]
  have f : batch (t+1)=sec (rep (batch t) 5) 3 := by
    rw [batch.next,batch.shift,if_neg a]
  simp only [Radix.input,Radix.branch,Radix.entry,Radix.cluster,Radix.residual,
    List.nil_append,List.append_nil,send.nil] at g
  rw [f]
  have b : (send 3 (rep (batch t) d.val)).write=3+d*offset t := by
    rw [Affine.endAt]
    change 3+jump (rep (batch t) d.val)=_
    rw [Radix.jumpCopies,batch.shift,(show ∀j : Digit,phase j.val=j by decide) d]
  rw [b] at g
  exact g

theorem renewed (t n q : Nat) (a : offset t≠0) (e : n+1=modulus t*(5*q)) :
    turns (state n) (t+1)=⟨3,rep (batch (t+1)) q⟩ := by
  apply bank
  rw [modulus.succ,if_neg a,Nat.mul_assoc,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum.Tap
