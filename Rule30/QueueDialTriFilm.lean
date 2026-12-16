import Rule30.CompassQueueFastFilm
import Rule30.QueueDialVote

/-! An 81-cell control word with three independent power-of-two
differences. The three highest differing sites occur at exactly
the ranks of the three new Queue data bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
open Vote (Bits)

def code (v : Bits) : Nat :=
  0x1afb7af72e863e6e22f16 ^^^ (v.a.toNat <<< 23) ^^^
    (v.b.toNat <<< 29) ^^^ (v.c.toNat <<< 40)

private theorem toggle (x t : Nat) :
    Ray.walk (x ^^^ 1) t=Ray.walk x t ^^^ 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Ray.walk,ih,Ray.walk,Ray.hop,Ray.hop,Nat.shiftRight_xor_distrib,
      Nat.shiftRight_xor_distrib,show (1:Nat)>>>1=0 by decide,
      show (1:Nat)>>>2=0 by decide,Nat.xor_zero,Nat.xor_zero,
      Nat.xor_assoc,Nat.xor_comm 1,Nat.xor_assoc]

private theorem other {x t : Nat} (h : Ray.walk x t=x ^^^ 1) :
    Ray.walk (x ^^^ 1) t=(x ^^^ 1) ^^^ 1 := by rw [toggle,h]

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem high0 : Ray.walk 0x1afb7af72e8 (16*2^9)=0x1afb7af72e8 ^^^ 1 :=
  Fast.Film.verify (w:=41) (n:=14) (by decide +kernel)

theorem high (v : Bits) :
    Ray.walk (code v >>> 40) (16*2^9)=(code v >>> 40) ^^^ 1 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact high0
  · exact other high0
  · exact high0
  · exact other high0
  · exact high0
  · exact other high0
  · exact high0
  · exact other high0

private theorem mid0 : Ray.walk 0xd7dbd7b97431f (16*2^14)=0xd7dbd7b97431f ^^^ 1 :=
  Fast.Film.verify (w:=52) (n:=19) (by decide +kernel)

private theorem mid1 : Ray.walk 0xd7dbd7b974b1f (16*2^14)=0xd7dbd7b974b1f ^^^ 1 :=
  Fast.Film.verify (w:=52) (n:=19) (by decide +kernel)

theorem mid (v : Bits) :
    Ray.walk (code v >>> 29) (16*2^14)=(code v >>> 29) ^^^ 1 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact mid0
  · exact mid1
  · exact other mid0
  · exact other mid1
  · exact mid0
  · exact mid1
  · exact other mid0
  · exact other mid1

private theorem low0 : Ray.walk 0x35f6f5ee5d0c7cd (16*2^17)=0x35f6f5ee5d0c7cd ^^^ 1 :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

private theorem low1 : Ray.walk 0x35f6f5ee5d2c7cd (16*2^17)=0x35f6f5ee5d2c7cd ^^^ 1 :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

private theorem low2 : Ray.walk 0x35f6f5ee5d0c78d (16*2^17)=0x35f6f5ee5d0c78d ^^^ 1 :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

private theorem low3 : Ray.walk 0x35f6f5ee5d2c78d (16*2^17)=0x35f6f5ee5d2c78d ^^^ 1 :=
  Fast.Film.verify (w:=58) (n:=22) (by decide +kernel)

theorem low (v : Bits) :
    Ray.walk (code v >>> 23) (16*2^17)=(code v >>> 23) ^^^ 1 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c
  · exact low0
  · exact low1
  · exact low2
  · exact low3
  · exact other low0
  · exact other low1
  · exact other low2
  · exact other low3

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
