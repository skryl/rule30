import Rule30.TrackPairReadArithmetic

/-! Recover the numeric proposal from the slot label using a high
terminator and one trailing-bit operation. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Serial (mark markSize unpack proposal)
set_option Elab.async false
set_option maxHeartbeats 1700000

def drop (x : Nat) := ((x-1 ^^^ x)+1).log2

theorem unpacked (n x : Nat) :
    (unpack n x).length=n ∧ bits (unpack n x)=x%2^n := by
  induction n generalizing x with
  | zero => simp [unpack,bits,mark,Nat.mod_one]
  | succ n ih =>
    rw [unpack,List.length_cons,bitsNext,(ih _).1,(ih _).2,Nat.pow_succ',Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with t|t <;> simp [t,Nat.add_comm]

theorem lowXor (x : Nat) : (x ^^^ (x+1))%2=1 := by
  rw [Nat.xor_mod_two_pow (n:=1)]
  change (x%2 ^^^ (x+1)%2)=1
  rcases Nat.mod_two_eq_zero_or_one x with d|d
  · rw [d,show (x+1)%2=1 by omega];rfl
  rw [d,show (x+1)%2=0 by omega];rfl

theorem power (z : Word) :
    2^(drop (mark z))=(mark z-1 ^^^ mark z)+1 ∧
    z.length-drop (mark z)=(proposal z).length ∧
    bits z/2^(drop (mark z))=bits (proposal z) := by
  induction z with
  | nil => rw [drop,show (mark []-1 ^^^ mark [])+1=2^1 by rfl,Nat.log2_two_pow];exact ⟨rfl,rfl,rfl⟩
  | cons b z ih =>
    have k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (markSize z).1
    have low := lowXor (mark (b::z)-1)
    rw [Nat.sub_add_cancel (show 1≤mark (b::z) by rw [mark];omega)] at low
    cases b with
    | true =>
      have a : (mark (true::z)-1 ^^^ mark (true::z))/2=0 := by
        rw [Nat.xor_div_two,mark,Bool.toNat_true,
          show (2*mark z+1-1)/2=(2*mark z+1)/2 by omega,Nat.xor_self]
      have e : (mark (true::z)-1 ^^^ mark (true::z))+1=2^1 := by omega
      rw [drop,e,Nat.log2_two_pow,bitsNext,proposal,List.length_cons,Bool.toNat_true]
      omega
    | false =>
      have a : (mark (false::z)-1 ^^^ mark (false::z))/2=(mark z-1 ^^^ mark z) := by
        rw [Nat.xor_div_two,mark,Bool.toNat_false,Nat.add_zero,
          show (2*mark z-1)/2=mark z-1 by omega,show 2*mark z/2=mark z by omega]
      have e : (mark (false::z)-1 ^^^ mark (false::z))+1=2^(drop (mark z)+1) := by
        rw [Nat.pow_succ,ih.1];omega
      rw [drop,e,Nat.log2_two_pow,bitsNext,proposal,List.length_cons,Bool.toNat_false,
        Nat.add_zero (2*bits z),Nat.pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0<2)]
      exact ⟨rfl,by have := ih.2.1;omega,ih.2.2⟩

theorem fromLabel (n x : Nat) :
    let z := unpack n x
    let b := x%2^n
    let d := drop (2^n+b)
    2^n+b=mark z ∧ n-d=(proposal z).length ∧ b/2^d=bits (proposal z) := by
  obtain ⟨l,e⟩ := unpacked n x
  have u : 2^n+x%2^n=mark (unpack n x) := by rw [bitMark,l,e]
  simp only [u]
  have a := (power (unpack n x)).2
  rw [l,e] at a
  exact ⟨True.intro,a⟩

end Rule30.TrackPairRead.Wide
