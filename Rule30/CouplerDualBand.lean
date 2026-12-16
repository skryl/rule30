import Rule30.CouplerDual

/-! Recover an armed Wicket after eleven matched symbols. The
second run starts at the firing word and has no surviving prefix
after six matched symbols. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

def states : Bool → Nat → Nat
  | false,0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | false,1 => 0x4444044444040444444404044404044404440444400404044444040444040444
  | false,2 => 0x8880088888080888888008088808088808800880800808088880080888080888
  | false,3 => 0x1110011111010111111001010101011101100110100101011110010101010111
  | false,4 => 0x220220022280a082820220002080a0822002a00202802080820220002080a082
  | false,5 => 0x11011004114105000500110411411500110114040140110005001104114114
  | false,6 => 0x82828002220080028282200022808000a0028002028000008280200022808000
  | false,7 => 0x2802000028002000a8022080280220002002800028022000a802208028022
  | false,8 => 0x1405110514011004141401011401100410051005140000001410010104011004
  | false,9 => 0x40000000440004004004000044000000040000004000040040040000440
  | false,10 => 0x400040404040400040004040404040004000400000400000400040404000400
  | false,11 => 0x4040040044000400004004000400040004400400400004000040040004000400
  | true,0 => 0x40000000000000004000000000000000400000000000000040000000000000
  | true,1 => 0x40000000000000004000000000000000400000000000000040000
  | true,2 => 0x8000000080000000800000000000000000000000800000008000000000000000
  | true,3 => 0x1000000000000000100000000000000010000000000000001
  | true,4 => 0x200000002000000000000000200000002000000000000000000000002
  | true,5 => 0x4000400000000000400000004000000000004000000000004
  | _,_ => 0

def selected : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0x4444444444444444444444444444444444444444444444444444444444444444
  | _ => 0x1111111111111111111111111111111111111111111111111111111111111111

set_option maxHeartbeats 14000000 in
theorem valid : ∀b : Bool,∀t : Fin 11, Valid (2+39*↑t.val) false 8
    (states b t.val &&& selected (target t.val).val) (states b (t.val+1)) :=
  by decide +kernel

theorem picks (x : Row) (a : Int) :
    (selected (trace x a 0).val).testBit (word x a 8)=true := by
  have e : ∀w : Fin 256,
      (selected (letter (w.val.testBit 0) (w.val.testBit 1)).val).testBit w.val=true :=
    by decide +kernel
  have r := e ⟨word x a 8,short ..⟩
  dsimp only at r
  rw [word_bit _ _ (show 0<8 by decide),word_bit _ _ (show 1<8 by decide),
    Int.natCast_zero,Int.add_zero] at r
  exact r

def Shows (x : Row) (a : Int) (n : Nat) := ∀t<n,trace x a t=target t

theorem narrow {b : Bool} (f : Base x a 2) (h : Shows x a n) (e : t≤n) (l : t≤11)
    (s : (states b 0).testBit (word x a 8)=true) :
    Band (run x t) a (2+39*↑t) 8 (states b t) := by
  induction t with
  | zero => exact ⟨f,s⟩
  | succ t ih =>
    obtain ⟨p,r⟩ := ih (by omega) (by omega)
    have q : (selected (target t).val).testBit (word (run x t) a 8)=true := by
      rw [←h t e]
      exact picks (run x t) a
    have y := Band.next (d:=false) (x:=run x t) (a:=a) (p:=2+39*↑t) (n:=8)
      (S:=states b t &&& selected (target t).val)
      ⟨p,by rw [Nat.testBit_and,r,q];rfl⟩ (valid b ⟨t,l⟩)
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at y
    exact y

theorem excludes (f : Base x a 2) (h : Shows x a n) (e : 6≤n) : word x a 6≠54 := by
  intro d
  have r : ∀u : Fin 256,u.val%64=54 → (states true 0).testBit u.val=true := by decide +kernel
  have q := r ⟨word x a 8,short ..⟩ ((Port.shrink x a 8 6 (by decide)).trans d)
  have w := (narrow f h e (by decide) q).2
  rw [show states true 6=0 from rfl,Nat.zero_testBit] at w
  contradiction

end Rule30.Coupler.Wicket.Dual
