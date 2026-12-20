import Rule30.LampStopMeterTapReport
import Rule30.LampStopMeterCompareAlarm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 14000000

/-!
Change the one already generated comparison bit at any matched record
between the mismatch and the receiver. The comparison then arrives
with the opposite sign and exactly the Compare.same number of pulses.
-/

namespace Field.Machine.Finite.Beacon.Tap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

theorem identity (c : Bool) : Works (register c) (register c) [] 0 := by
  intro x s n hn h d a
  exact ⟨⟨h,d⟩,rfl⟩

namespace Pair
open Compare

variable {p q : Bits} {k m n d : Nat}

def routes (p : Bits) : Nat → List Bool
  | 0 => []
  | k+1 => Compare.path (p k)++routes p k

theorem passed (p : Bits) (k : Nat) (c : Bool) :
    Works (register c) (register c) (routes p k) (4*k) := by
  induction k with
  | zero => exact identity c
  | succ k ih =>
    rw [routes,show 4*(k+1)=4+4*k by omega]
    exact Works.follow (Compare.relay (p k) c) ih

theorem placed (a : ∀j<k,p j=q j) (h : n+Compare.edge k=d) :
    drop (line (Compare.board p q) d) n=prefixTape (routes p k) Ripple.tail := by
  induction k generalizing n with
  | zero =>
    funext i
    rw [drop,line,Compare.west _ _ _ (by unfold Compare.edge at h;omega),wallpaper,
      show (-((↑d:Int)-↑(n+i:Nat))%20).toNat=i%20 by unfold Compare.edge at h;omega]
    have g : ∀j : Fin 20,picture j 0=(Ripple.code true false).testBit j := by decide +kernel
    exact g ⟨i%20,by omega⟩
  | succ k ih =>
    have t := Compare.plate p q (k:=k) (n:=n) (d:=d) (by unfold Compare.edge at *;omega)
    rw [←a k (by omega)] at t
    rw [routes,pack,Compare.same t,ih (fun i l => a i (by omega)) (by unfold Compare.edge at *;omega)]

theorem installed (a : ∀j<k,p j=q j) : Installed (Compare.board p q) (Compare.edge k) (routes p k) := by
  have w : width (routes p k)=76*k := by
    clear a
    induction k with
    | zero => rfl
    | succ k ih => rw [routes,count,Compare.length,ih];omega
  exact ⟨by rw [w]; rfl,fun _ => placed a rfl⟩

theorem receives (h : Compare.Mismatch p q m) (r : Nat) (a : m=k+r) :
    Entry (Compare.board p q) (Compare.edge k) (2+4*r) (p m) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero] at a
    subst m
    intro limit
    have t := Compare.plate p q (k:=k) (n:=limit+2) (d:=limit+2+76+Compare.edge k)
      (by omega)
    exact ⟨limit+2+76,by omega,by omega,Compare.launch h.1 t⟩
  | succ r ih =>
    intro limit
    obtain ⟨n,l,b,f⟩ := ih (k:=k+1) (by omega) limit
    have g := Compare.plate p q (k:=k) (n:=n) (d:=n+Compare.edge (k+1)) (by unfold Compare.edge;omega)
    rw [←h.2 k (by omega)] at g
    have j := Compare.skip b f g
    rw [show n+Compare.edge (k+1)=n+76+Compare.edge k by unfold Compare.edge;omega,
      show 2+4*r+4=2+4*(r+1) by omega] at j
    exact ⟨n+76,by omega,by omega,j⟩

def incoming (m k : Nat) := 2+4*(m-(k+1))

theorem causal (h : Compare.Mismatch p q m) (l : k<m) :
    Effect (Compare.board p q) (Compare.edge (k+1)) (incoming m k) (p m) (2+4*m) (!p m) := by
  have a := receives (k:=k+1) h (m-(k+1)) (by omega)
  have b := installed (k:=k+1) (p:=p) (q:=q) (fun j z => h.2 j (by omega))
  rw [routes] at b
  have f := effect a b (compare _) (passed _ _ _)
  rw [show 2+4*(m-(k+1))+4+4*k=2+4*m by omega] at f
  exact f

end Pair
end Field.Machine.Finite.Beacon.Tap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
