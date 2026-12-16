import Rule30.WatchHeadCanalHarborContacts

/-! A real raw Bobbin header on the anchored board.
The physical key gives only the first input record. Full queue
decoding for longer tapes still takes the external launch age. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Fast (Top Clock)
open Flare.Retry
open Compass.Pulse (Word)
open Unison (bobbin)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option Elab.async false

variable (u : Word)

def clock : Clock where
  x := board u.head?
  d := 54
  P := 256
  E := Queue.launch 0 (Unison.input u)
  H := by
    apply ((test u.head?).upper).returns (k:=12)
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  B j := ((54:Int)-Anchor.inspect (2^(8+j))).toNat
  L j := by
    have s := Anchor.deep (2^(8+j))
    have b : 0≤(↑(2^(8+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 256*2^j=2^(8+j) by rw [Nat.pow_add],
      show (54:Int)-↑((54:Int)-Anchor.inspect (2^(8+j))).toNat=
        Anchor.inspect (2^(8+j)) by omega]
    exact Anchor.changed (test u.head?).prepared _

theorem loaded : (clock u).Loaded bobbin := by
  have h : (List.ofFn fun i : Fin (Fast.raw bobbin).length =>
      (Ray.walk (fuel u.head? >>> 13) 255).testBit i.val)=Fast.raw bobbin := by
    generalize u.head?=v
    rcases v with (_|(_|_)) <;> decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  exact (((test u.head?).upper).higher 13).run 255 i.val

private theorem location (j k : Nat)
    (h : Ray.walk (fuel u.head? >>> k) (256*2^j)=(fuel u.head? >>> k) ^^^ 1) :
    (clock u).tap j=42+↑k :=
  (clock u).locate (((test u.head?).upper).higher k) j h

theorem positions :
    (clock u).tap 1=51 ∧ (clock u).tap 2=49 ∧
    (clock u).tap 4=44 ∧ (clock u).tap 5=42 := by
  refine ⟨location u 1 9 ?_,location u 2 7 ?_,location u 4 2 ?_,location u 5 0 ?_⟩
  all_goals generalize u.head?=v
  all_goals rcases v with (_|(_|_)) <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
