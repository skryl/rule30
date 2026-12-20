import Rule30.LampStopQuintWakePair
import Rule30.LampStopQuintWakeGate
import Rule30.GridRevisitClockRailBeatStation

/-!
The periodic stock between an arbitrary starting distance and the
listener carries the ordinary twelve-tick beat right up to the first
underflow. At the break, the wake has already reached the station.
-/
namespace Rule30.LampStop.Quint.Wake
open Grid.Revisit.ClockRail
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

def western (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => add (western w n)

variable {x : Row} {j : Int} {b c : Bool} {t n w : Nat}

theorem Patch.cover (h : Patch x j n w) (k : Nat) :
    Patch x (j-60*k) (60*k+n) (western w k) := by
  induction k with
  | zero => simpa [western]
  | succ k ih =>
    rw [western,show j-60*↑(k+1:Nat)=j-60*↑k-60 by omega,
      show 60*(k+1)+n=60+(60*k+n) by omega]
    exact ih.left

theorem Known.read (h : Known x j n w) {d : Nat} (l : t≤d) (r : d+t<n) :
    run x t (j+↑d)=(layer w t).testBit (d-t) := by
  rw [show j+↑d=j+t+↑(d-t:Nat) by omega]
  exact h.layers t _ (by omega)

theorem Pair.now (h : Pair x j b c) :
    (∀t<6,run x t j=Beat.normal t) ∧ run x 6 j=true ∧ run x 4 (j+4)=b := by
  have z : ∀b c, 120≤span b c ∧
      (∀t : Fin 6,(layer (western (mark b c) 1) t.val).testBit (60-t.val)=Beat.normal t.val) ∧
      (layer (western (mark b c) 1) 6).testBit (60-6)=true ∧
      (layer (western (mark b c) 1) 4).testBit (64-4)=b := by decide +kernel
  obtain ⟨a,q,r,s⟩ := z b c
  have e := (Patch.cover h 1).2
  refine ⟨fun t l => ?_,?_,?_⟩
  · rw [show j=j-60*↑(1:Nat)+↑(60:Nat) by omega,e.read (t:=t) (d:=60) (by omega) (by omega)]
    exact q ⟨t,l⟩
  · rw [show j=j-60*↑(1:Nat)+↑(60:Nat) by omega,e.read (t:=6) (d:=60) (by omega) (by omega)]
    exact r
  rw [show j+4=j-60*↑(1:Nat)+↑(64:Nat) by omega,e.read (t:=4) (d:=64) (by omega) (by omega)]
  exact s

def Ordinary (w : Nat) := ∀t : Fin 180, (layer w t.val).testBit (180-t.val)=Beat.normal t.val

private theorem near (b c : Bool) : Ordinary (western (mark b c) 4) := by
  unfold Ordinary
  revert b c
  decide +kernel

private theorem middle (b c : Bool) : Ordinary (western (mark b c) 5) := by
  unfold Ordinary
  revert b c
  decide +kernel

private theorem far : Ordinary (western tile 5) := by
  unfold Ordinary
  decide +kernel

theorem Pair.early (h : Pair x j b c) (k : Nat) (l : t<180) :
    run x t (j-60*↑(k+1:Nat))=Beat.normal t := by
  have a : 120≤span b c := (by decide +kernel : ∀b c,120≤span b c) b c
  match k with
  | 0 =>
    have e := (Patch.cover h 4).2
    rw [show j-60*↑(0+1:Nat)=j-60*↑(4:Nat)+↑(180:Nat) by omega,
      e.read (t:=t) (d:=180) (by omega) (by omega)]
    exact near b c ⟨t,l⟩
  | 1 =>
    have e := (Patch.cover h 5).2
    rw [show j-60*↑(1+1:Nat)=j-60*↑(5:Nat)+↑(180:Nat) by omega,
      e.read (t:=t) (d:=180) (by omega) (by omega)]
    exact middle b c ⟨t,l⟩
  | k+2 =>
    have p : Patch x (j-60*(↑k+1)) 60 tile :=
      ⟨by simpa using h.1.before (k+1),h.1 k⟩
    have e := (p.cover 5).2
    rw [show j-60*↑(k+2+1:Nat)=j-60*(↑k+1)-60*↑(5:Nat)+↑(180:Nat) by omega,
      e.read (t:=t) (d:=180) (by omega) (by omega)]
    exact far ⟨t,l⟩

end Rule30.LampStop.Quint.Wake
