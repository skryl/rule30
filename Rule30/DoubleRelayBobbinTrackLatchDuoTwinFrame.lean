import Rule30.FlareBeamCone

/-! A finite aperture shifts one site west per tick. Its eastern
edge admits no unaccounted bits, even with an arbitrary tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def Frame (x : Row) (a p : Int) (w : Nat) := Base x a p ∧ wrd x a 43=w

def walk (p : Int) (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => pass 43 (p+38*↑n) true (walk p w n)

def matchBand (w s n mask : Nat) (p : Int) :=
  w%2^s=Beam.prefixAt p s ∧ mask.testBit ((w >>> s)%2^n)=true

instance (w s n mask : Nat) (p : Int) : Decidable (matchBand w s n mask p) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace Frame
variable {x : Row} {a p r : Int} {w s n mask : Nat}

theorem advance (g : Frame x a p w) (t : Nat) :
    Frame (run x t) (a-↑t) (p+38*↑t) (walk p w t) := by
  induction t with
  | zero => simpa only [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
      Int.add_zero,walk] using g
  | succ t ih =>
    let u := run x t
    let j := a-t
    let q := p+38*↑t
    have e : a-↑(t+1)=j-1 := by unfold j;omega
    have c : u (j-1)=bit (q-1) := by
      rw [show u (j-1)=bit (q+(j-1-j)) from ih.1 _ (by unfold j;omega),
        show q+(j-1-j)=q-1 by omega]
    have b : u (j-2)=bit (q-2) := by
      rw [show u (j-2)=bit (q+(j-2-j)) from ih.1 _ (by unfold j;omega),
        show q+(j-2-j)=q-2 by omega]
    rw [run,e]
    constructor
    · rw [show p+38*↑(t+1)=q+39-1 by unfold q;omega]
      exact ih.1.next (d:=true) (.inl rfl)
    have v := Center.Masks.word_next u (j-2) 43
    rw [show j-2+1=j-1 by omega,b,show wrd u (j-1) (43+1) =
      (u (j-1)).toNat+2*wrd u (j-1+1) 43 by rfl,c,Int.sub_add_cancel] at v
    rw [walk,pass,if_pos rfl,←ih.2,Nat.mod_eq_of_lt (short ..)]
    exact v

theorem sensor (g : Frame x a p w) (s : Nat) (h : s<43) :
    x (a+↑s)=w.testBit s := by
  rw [←g.2,word_bit _ _ h]

theorem segment (g : Frame x a p w) (h : s+n≤43) :
    (w >>> s)%2^n=wrd x (a+↑s) n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases v : i<n
  · rw [decide_eq_true v,Bool.true_and,Nat.testBit_shiftRight,
      ←g.sensor _ (by omega),word_bit _ _ v,show a+↑(s+i)=a+↑s+↑i by omega]
  rw [decide_eq_false v,Bool.false_and,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt v)))]

theorem band (g : Frame x a p w) (h : s+n≤43) (e : (p+↑s)%143=r%143)
    (q : matchBand w s n mask p) : Band x (a+↑s) r n mask := by
  apply Band.phase (p:=p+↑s) _ e
  constructor
  · intro i l
    by_cases f : i<a
    · rw [g.1 i f]
      apply congrArg bit
      omega
    let j := (i-a).toNat
    have t : j<s := by unfold j;omega
    have b := congrArg (fun u : Nat => u.testBit j) q.1
    dsimp only at b
    rw [Nat.testBit_mod_two_pow,decide_eq_true t,Bool.true_and,
      ←g.sensor _ (by omega),Beam.prefixBit _ (by omega) t,
      show a+↑j=i by unfold j;omega] at b
    rw [b]
    apply congrArg bit
    unfold j
    omega
  rw [←g.segment h]
  exact q.2

def block (x : Row) (i : Int) : Row := fun j => if j=i then true else x j

theorem force (g : Frame x a p w) (s : Nat) (h : s<43) :
    Frame (block x (a+↑s)) a p (w ||| 2^s) := by
  constructor
  · intro i l
    rw [block,if_neg (by omega),g.1 _ l]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or,Nat.testBit_two_pow]
  by_cases f : i<43
  · rw [word_bit _ _ f,←g.sensor _ f,block]
    by_cases e : s=i
    · subst s;simp
    rw [if_neg (by omega)]
    simp [e,Ne.symm e]
  have e : s≠i := by omega
  rw [←g.2,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt f))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt f)))]
  simp [e,Ne.symm e]

end Frame
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
