import Rule30.BobbinRelayRailTwentyThreeParallelFieldEcho

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

/-!
A fixed site in the twenty-ray repeating output field has a thirty-tick
trace. The reference here is the actual two-sided stock with no emitter.
-/

namespace Field.Machine.Finite.Beacon
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def pattern : Nat → Nat
  | 0 => 0x10d5e24e
  | 1 => 0x17bd0a48
  | 2 => 0x1c236f6a
  | _ => 0x11aed8df

def picture (z t : Nat) : Bool :=
  (pattern (z%4)).testBit ((t+24*(z/4))%30)

def beat (k t : Nat) : Bool := (pattern 0).testBit ((t+24*k)%30)

theorem phase (k t : Nat) : picture (4*k) t=beat k t := by
  rw [picture,beat,show 4*k%4=0 by omega,show 4*k/4=k by omega]

theorem periodic (z t : Nat) : picture z t=picture (z%20) (t%30) := by
  rw [picture,picture,show z%20%4=z%4 by omega,
    show (t+24*(z/4))%30=(t%30+24*(z%20/4))%30 by omega]

theorem clock (z t : Nat) : picture (z+1) (t+1)=localRule (picture (z+2) t)
    (picture (z+1) t) (picture z t) := by
  have h : ∀ k : Fin 20, ∀ s : Fin 30, picture (k.val+1) (s.val+1)=
      localRule (picture (k.val+2) s) (picture (k.val+1) s) (picture k s) := by
    decide +kernel
  have g := h ⟨z%20,by omega⟩ ⟨t%30,by omega⟩
  dsimp only at g
  rw [show picture (z+1) (t+1)=picture (z%20+1) (t%30+1) by
        rw [periodic,periodic (z%20+1),show (z+1)%20=(z%20+1)%20 by omega,
          show (t+1)%30=(t%30+1)%30 by omega],
      g, periodic (z+2), periodic (z+1),periodic z,
      periodic (z%20+2),periodic (z%20+1),
      show (z+2)%20=(z%20+2)%20 by omega,show (z+1)%20=(z%20+1)%20 by omega,
      Nat.mod_mod]

def wallpaper (j : Int) := picture (-j%20).toNat 0

theorem passive (j : Int) (t : Nat) :
    Rule30.run wallpaper t j=picture (-j%20).toNat t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.step,ih,ih,ih]
    let k := (-(j+1)%20).toNat
    have h (w : Nat) (x : Int) (l : (w%20)=(-x%20).toNat) (s : Nat) :
        picture (-x%20).toNat s=picture w s := by
      rw [←l,periodic w,periodic (w%20),Nat.mod_mod]
    rw [h (k+1) j (by unfold k; omega),h (k+2) (j-1) (by unfold k; omega),
        h (k+1) j (by unfold k; omega),clock]

variable {x : Tape} {n : Nat}

theorem cone (h : drop x n=Ripple.tail) (z t : Nat) (l : t≤z) :
    steps x t (n+z+t)=picture z t := by
  induction t generalizing z with
  | zero =>
    change drop x n z=_
    rw [h,periodic]
    have e : ∀ i : Fin 20, (Ripple.code true false).testBit i=picture i 0 := by
      decide +kernel
    exact e ⟨z%20,by omega⟩
  | succ t ih =>
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤z)
    rw [Nat.add_comm 1 z,clock,steps,show n+(z+1)+(t+1)=n+z+t+2 by omega,push,
      show n+z+t+2=n+(z+2)+t by omega,show n+z+t+1=n+(z+1)+t by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
