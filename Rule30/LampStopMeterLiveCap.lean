import Rule30.LampStopMeterLiveZero
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000

/-!
A fixed 266-ray word normalizes either value of the live register
to true at the same pulse cost. This permits an independent zero
test of any excess, without advance knowledge of the live register.
-/

namespace Field.Machine.Finite.Beacon.Cap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def normalize := parse "1010110100110000"

open Link in
theorem reset (c : Bool) : Works (register c) (register true) normalize 15 := by
  cases c
  · exact e89.follow (e11.follow (e62.follow (e80.follow (e52.follow (e47.follow
      (e11.follow (e62.follow (e34.follow (e20.follow (e67.follow (e53.follow
      (e30.follow (e10.follow (e35.follow e2))))))))))))))
  exact e95.follow (e27.follow (e50.follow (e12.follow (e63.follow (e59.follow
    (e41.follow (e57.follow (e35.follow (e2.follow (e94.follow (e94.follow
    (e26.follow (e16.follow (e37.follow e4))))))))))))))

def attach (x : Row) (e : Nat) (w : List Bool) : Row := fun j =>
  if j≤↑(20+width w:Nat) then prefixTape w Ripple.tail (↑(20+width w:Nat)-j).toNat
  else x (j+↑e-↑(20+width w:Nat))

def final (x : Row) (e N : Nat) := close (due 5 (N+15) true) (attach x e normalize)

variable {x : Row} {e N i k : Nat} {c : Bool} {w : List Bool}

theorem clock (x : Row) (e : Nat) (w : List Bool) (j : Int) (l : j≤20) :
    attach x e w j=wallpaper j := by
  rw [attach,if_pos (by omega),show (↑(20+width w:Nat)-j).toNat=width w+(20-j).toNat by omega,
    late,wallpaper,show (-j%20).toNat=(20-j).toNat%20 by omega]
  have g : ∀u : Fin 20,picture u 0=(Ripple.code true false).testBit u := by decide +kernel
  exact (g ⟨(20-j).toNat%20,by omega⟩).symm

theorem connected (h : Tap.Entry x e i c)
    (g : Works (register c) (register true) w k) :
    Tap.Entry (attach x e w) 20 (i+k) true := by
  intro d
  obtain ⟨n,v,a,r⟩ := h d
  let D := n+width w+20
  let y := line (attach x e w) D
  have t : Running y n i c := by
    apply Fixed.localState a r
    intro j l
    rw [line,show y j=(attach x e w) (↑D-↑j) by rfl,attach,if_neg (by unfold D;omega)]
    congr 1
    unfold D
    omega
  have p : drop y n=prefixTape w Ripple.tail := by
    funext j
    rw [drop,show y (n+j)=(attach x e w) (↑D-↑(n+j:Nat)) by rfl,attach,if_pos (by unfold D;omega),
       show ((↑(20+width w:Nat):Int)-(↑D-↑(n+j:Nat))).toNat=j by unfold D;omega]
  exact ⟨_,by omega,by omega,transfer g a t p Ripple.stable⟩

theorem signal (h : Tap.Entry x e i c) (l : N≤i) :
    rings (final x e N) ↔ i=N := by
  rw [final,zero (clock _ _ _) (connected h (reset c)) (by omega)]
  omega

theorem source (x : Row) (e N : Nat) (j : Int) (l : 286<j) :
    final x e N j=x (j+↑e-286) := by
  rw [final,close,if_neg (by omega),attach,show width normalize=266 by rfl,if_neg (by omega)]
  rfl

theorem independent (x y : Row) (e f N : Nat) (j : Int) (l : j≤286) :
    final x e N j=final y f N j := by
  rw [final,final,close,close]
  split
  · rfl
  rw [attach,attach,show width normalize=266 by rfl,if_pos (by omega),if_pos (by omega)]

end Field.Machine.Finite.Beacon.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
