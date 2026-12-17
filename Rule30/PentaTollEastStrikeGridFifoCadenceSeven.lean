import Rule30.PentaTollEastStrikeGridFifoCadenceLate

/-! Time division for a recording that carries its own clock.
The modulus seven is odd. Since 2³ = 1 modulo seven, one can
reserve phase five and still revisit every dyadic time residue on
every desired ray. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200

def adjust (u : Nat) := 12-u%7

theorem power (e : Nat) : 2^(3*e)%7=1 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem adjusted (u e : Nat) : (u+2^(3*e)*adjust u)%7=5 := by
  rw [Nat.add_mod,Nat.mul_mod,power]
  unfold adjust
  omega

def date (j : Int) (e s cut : Nat) :=
  let u := 2^block j (3*e+5) s cut+s
  u+2^(3*e)*adjust u

theorem route (j : Int) (e s cut : Nat) :
    let t := date j e s cut
    cut<t ∧ t%7=5 ∧ axis t=j ∧ ∃v,t=s+2^e*v := by
  let q := block j (3*e+5) s cut
  let u := 2^q+s
  let a := adjust u
  have l := early j (3*e+5) s cut
  have b : 3*e+5≤q := by unfold q block;omega
  have c : s.log2+1+1≤q := by unfold q block;omega
  have d : cut<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q block;omega))
  have z : s+2^(3*e)*a<2^q := by
    have r : s<2^(s.log2+1) := Nat.lt_log2_self
    have g := Nat.pow_le_pow_right (by decide : 0<2) c
    have h := Nat.pow_le_pow_right (by decide : 0<2) b
    have v : 2^(3*e)*a≤2^(3*e)*12 :=
      Nat.mul_le_mul_left _ (by unfold a adjust;omega)
    rw [Nat.pow_succ] at g
    rw [Nat.pow_add,show 2^5=32 by decide] at h
    omega
  have g : q.log2=exponent j (3*e+5) s cut := logarithm (by omega)
  change cut<2^q+s+2^(3*e)*a ∧ (2^q+s+2^(3*e)*a)%7=5 ∧
    axis (2^q+s+2^(3*e)*a)=j ∧ ∃v,2^q+s+2^(3*e)*a=s+2^e*v
  refine ⟨by omega,adjusted u e,?_,?_⟩
  · rw [axis,Nat.add_assoc,logarithm z,g,
      show q-2^exponent j (3*e+5) s cut=index j by unfold q block;omega,invert]
  obtain ⟨v,y⟩ := Nat.pow_dvd_pow 2 (show e≤q by omega)
  obtain ⟨w,x⟩ := Nat.pow_dvd_pow 2 (show e≤3*e by omega)
  exact ⟨v+w*a,by rw [Nat.mul_add,←Nat.mul_assoc,←x,←y];omega⟩

def lookup (cut i t : Nat) :=
  let j := Reader.site t-t
  date j (budget i j) t cut

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Sync
