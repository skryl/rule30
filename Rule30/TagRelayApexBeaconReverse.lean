import Rule30.TagRelayApexSeven
import Rule30.TagRelayApexStream
import Rule30.PacketSpatial

/-! Recover the launch prefix by two applications of left permutivity. The fixed launch and every installed receiver have the same 1,280-cell zero strip at tick 22. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

open Rule30.Packet (Has evolve agree)
open Plan.Packed (join)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (cancel)

theorem rewind {x y : Row} {t : Nat} {a b : Int}
    (e : ∀j,b≤j → j<b+2*↑t → x j=y j)
    (f : ∀j,a≤j → j<b → run x t (j+↑t)=run y t (j+↑t))
    (j : Int) (l : a≤j) (u : j<b+2*↑t) : x j=y j := by
  by_cases s : b≤j
  · exact e _ s u
  have z (k : Nat) (w : a≤b-1-k) : x (b-1-k)=y (b-1-k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      apply cancel (t:=t) _ (f _ w (by omega))
      intro r p q
      by_cases h : r≤k
      · rw [show b-1-↑k+↑r=b-1-↑(k-r:Nat) by omega]
        exact ih _ (by omega) (by omega)
      exact e _ (by omega) (by omega)
  have h := z (b-1-j).toNat (by omega)
  rwa [show b-1-↑(b-1-j).toNat=j by omega] at h

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem blank : ∀i : Nibble,
    agree 1280 (evolve (join 1 1307 (Fixed.shared >>> 2660) (code i)) 22) 0=true :=
  by decide +kernel

variable {x y : Row} {r : Receiver} {n : Nat} {i : Nibble}

theorem fixedBlank (g : Ready x Fixed.lower i) (j : Int) (l : -1285≤j) (h : j< -5) :
    run x 22 j=false := by
  have a : Has x (-1307) 1307 (Fixed.shared >>> 2660) := by
    intro k v
    rw [Nat.testBit_shiftRight,g.base _ (by omega),Fixed.lower,if_neg (by omega)]
    congr 1;omega
  have b : Has x (-1307+↑(1307:Nat)) (span i) (code i) := g.word
  have w : 27≤span i := (by decide : ∀v,27≤span v) _
  have v := ((a.append b).after 22 (m:=1280) (by omega)).replace (Nat.le_refl _) (blank i)
  have k := v (j+1285).toNat (by omega)
  rw [show -1307+↑(22:Nat)+↑(j+1285).toNat=j by omega] at k
  simpa using k.symm

theorem installedBlank (g : Ready x (route r n y) i) (j : Int) (l : -1285≤j) (h : j< -5) :
    run x 22 j=false := by
  have v := (stage (y:=Holly.Home.cold (r.arm plan west n y)) g).base (j+5) (by omega)
  rwa [view,show (-5:Int)+(j+5)=j by omega,Holly.Home.cold,if_neg (by omega)] at v

end Rule30.TagRelay.Apex.Beacon
