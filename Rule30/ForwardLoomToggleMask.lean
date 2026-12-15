import Rule30.ForwardLoomMemoryCascade

/-! A moving width-ten proof can be checked using the same masks
as the fixed Flare shield. Shifted steps have two known inputs
below the cut and need no extra upper input. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Masks (image compact image_bit compact_even)

def incoming (w : Nat) (p : Int) (z : Nat) :=
  let top := image w z >>> (bit (p-2)).toNat
  compact w (compact (w+1) top (w+1) >>> (bit (p-1)).toNat) w

def check (p : Int) (d : Bool) (w s z : Nat) :=
  if d then (s &&& incoming w p z)==s
  else (s &&& (admissible w p &&& Center.Masks.pre w (bit (p-1)) z))==s

theorem proof {w s z : Nat} {p : Int} {d : Bool} (hw : 0<w)
    (h : check p d w s z=true) : Valid p d w s z := by
  cases d
  · exact fixed hw (beq_iff_eq.mp h)
  have e : s &&& incoming w p z=s := beq_iff_eq.mp h
  intro v a
  have b := Nat.mod_lt v.val (Nat.two_pow_pos w)
  have f : (bit (p-1)).toNat+2*(v.val%2^w)<2^(w+1) := by
    have l := Nat.pow_succ (2:Nat) w
    cases bit (p-1) <;> simp <;> omega
  have q := congrArg (fun x => x.testBit (v.val%2^w)) e
  dsimp only at q
  rw [Nat.testBit_and,a,Bool.true_and,incoming] at q
  rw [compact_even _ b,Nat.testBit_shiftRight,compact_even _ f,Nat.testBit_shiftRight,
      image_bit _ _ f] at q
  exact ⟨.inl rfl,q⟩

end Rule30.ForwardLoom.Toggle
