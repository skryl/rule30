import Rule30.DoubleRelayFixedSim

/-!
Each little-endian input bit has exactly one slot. All transfer
capacities depend solely on the word length. No sequence of
input-dependent transfer sizes is supplied to the encoder.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape flow low)

abbrev Bits := List Bool

def cap (w : Nat) := 2^w-1

def schedule : Bits → Tape
  | [] => [0,0]
  | b::bs => slice (cap bs.length) b (copies back (cap bs.length) (schedule bs))

def width : Nat → Nat
  | 0 => 2
  | w+1 => 10*cap w+5+width w

theorem length (bs : Bits) : (schedule bs).length=width bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [schedule,sliceLength,copiesLength,show back.length=5 by rfl,ih,
      List.length_cons,width];omega

theorem exactSize (w : Nat) : width w+5*w+8=10*2^w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [width,cap,Nat.pow_succ]
    have h : 0<2^w := Nat.pow_pos (by omega)
    omega

theorem bound (bs : Bits) : value bs≤cap bs.length := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [value,List.length_cons,cap,Nat.pow_succ]
    rw [cap] at ih
    have h : 0<2^bs.length := Nat.pow_pos (by omega)
    cases b <;> simp <;> omega

theorem tailValue (b : Bool) (bs : Bits) : value (b::bs)/2=value bs ∧ low (value (b::bs))=b := by
  cases b <;> simp [value,low] <;> omega

theorem pad (bs : Bits) :
    Fit (levels (value bs)) (copies back (cap bs.length) (schedule bs)) := by
  induction bs with
  | nil => rw [value,zero];exact .same _
  | cons b bs ih =>
    by_cases h : value (b::bs)=0
    · have g := (tailValue b bs).1
      rw [h] at g
      have e : b=false := by
        have := (tailValue b bs).2
        rw [h] at this;exact this.symm
      subst b
      rw [←g] at ih
      rw [h,schedule]
      apply Fit.fit (n:=0) _ backBit (Nat.zero_le _)
      apply Fit.fit (n:=0) _ unitBit (Nat.zero_le _)
      exact Fit.extra (tailBit false) ih
    rw [positive _ (by omega),front,(tailValue b bs).1,(tailValue b bs).2,schedule,slice,slice]
    exact Fit.fit (Fit.fit (ih.prefix _) unitBit (bound _)) backBit (bound _)

theorem place (a n : Nat) (b : Bool) (bs : Bits) (e : a+n=value bs) :
    Fit (bank a n b) (schedule (b::bs)) := by
  have h := bound bs
  rw [bank,e,schedule,slice,slice]
  exact Fit.fit ((pad bs).prefix _) unitBit (by omega)

theorem result (bs : Bits) (q : Bool) : flow (schedule bs) q=mix (tm (value bs)) q := by
  have u := (pad bs).flow q
  rwa [steady back backBit,carries] at u

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
