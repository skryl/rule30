import Rule30.TrackBeaconWord

/-! A candidate stack plus the payload can be certified by a finite
band on the moving row. Neither candidate is built into the parser.
The necessary width depends on the candidate and the launch number. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass

def width (P v : Word) := 3*v.length+(15+(3*P.length+3))

theorem cut {a b j k : Nat} (h : a%2^k=b%2^k) (e : j≤k) : a%2^j=b%2^j := by
  have d := Nat.pow_dvd_pow 2 e
  rw [←Nat.mod_mod_of_dvd a d,h,Nat.mod_mod_of_dvd _ d]

theorem cancel {a b c d : Nat} (h : (c+a)%d=(c+b)%d) : a%d=b%d := by
  have u := Nat.mod_add_div (c+a) d
  have v := Nat.mod_add_div (c+b) d
  rw [h] at u
  have e : a+d*((c+b)/d)=b+d*((c+a)/d) := by omega
  rw [←Nat.add_mul_mod_self_left a d ((c+b)/d),e,Nat.add_mul_mod_self_left]

theorem bits {P Q u v : Word} (h : code P u%32768=code Q v%32768) : tip u=tip v := by
  obtain ⟨a,x⟩ := total P u
  obtain ⟨b,y⟩ := total Q v
  rw [x,y,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at h
  have := marker.bound u.length
  have := marker.bound v.length
  cases eu : tip u <;> cases ev : tip v <;> simp only [eu,ev,Bool.toNat_true,Bool.toNat_false] at h <;> first | rfl | omega

theorem split {P Q u v : Word} (h : code P u%2^width Q v=code Q v%2^width Q v) :
    P=Q ∧ u=v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil =>
      unfold width at h
      rw [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.pow_add,code,code,
        show (2:Nat)^15=32768 by decide,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at h
      have g := Nat.eq_of_mul_eq_mul_left (by decide : 0<32768) h
      have d := Queue.bounded Q
      rw [Nat.mod_eq_of_lt (show Queue.body Q<2^(3*Q.length+3) by rw [Nat.pow_add];omega)] at g
      exact ⟨Queue.Fast.tape P Q g,rfl⟩
    | cons b u =>
      have g := cut (j:=3) h (by unfold width;omega)
      rw [code,code] at g
      omega
  | cons b v ih =>
    cases u with
    | nil =>
      have g := cut (j:=3) h (by unfold width;omega)
      rw [code,code] at g
      omega
    | cons a u =>
      have e : a=b := bits (u:=a::u) (v:=b::v) (P:=P) (Q:=Q)
        (cut (j:=15) h (by unfold width;omega))
      subst a
      rw [code,code,show width Q (b::v)=3+width Q v by unfold width;rw [List.length_cons];omega,
        Nat.pow_add,show (2:Nat)^3=8 by decide] at h
      have g := cancel h
      rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at g
      obtain ⟨rfl,rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<8) g)
      exact ⟨rfl,rfl⟩

end Rule30.TrackBeacon
