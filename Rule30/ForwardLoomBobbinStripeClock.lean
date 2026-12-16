import Rule30.ForwardLoomBobbinStripePromise
import Rule30.ForwardLoomBraidBell110BobbinReader

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! The same physical row supplies the calibrated moving clock.
The external parser advances on 256-tick strobes. -/
theorem pedestal (w : Word) : Lower (board w) 0 11 := by
  intro i
  rw [west (by omega),base,Poll.seaLower]

theorem returnWest (w : Word) : Lower (board w) (-82) 0 := by
  have a := (pedestal w).west.west
  exact a.phase (by decide)

theorem commonWest (w v : Word) (n : Nat) (i : Int) (l : i<143) :
    board w (i-533*↑n)=board v i := by
  rw [west (by omega),west l,base,Poll.sea,Poll.sea]
  congr 2
  omega

theorem topWord (w : Word) : Fast.Top (board w) (root w) Port.header := by
  intro i
  have e : roof w<root w := by unfold root;omega
  rw [board,if_neg (by omega),if_neg (by omega),show (root w+↑i-root w).toNat=i by omega]

def sender (w : Word) : Fast.Clock where
  x := board w
  d := root w
  P := 256
  E := Binary.age 0 w
  B := fun j => Canal.witness (-82) (root w) (256*2^j)
  H := by
    have h := (topWord w).returns (k:=0) (P:=256) (by rw [Port.beats])
    simpa using h
  L := by
    intro j
    have v := (returnWest w).changed (root w) (8+j)
    rw [Nat.pow_add] at v
    exact v

theorem actual (w : Word) : (sender w).x=board w := rfl

theorem loaded (w : Word) : Binary.Loaded (sender w) source := by
  apply Eq.trans _ Port.contents
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [actual,show (sender w).d=root w from rfl,topWord w]

theorem program (w : Word) (t : Nat) :
    Binary.table (sender w) 21 ((sender w).row t)=Port.program :=
  Binary.read _ (loaded w) t

theorem visit (w : Word) (k t : Nat) :
    Port.Visit (sender w) k t ↔ Flare.Focus.Path.live source w k ∧ t=Binary.elapsed source w k :=
  Port.exactVisit (loaded w) rfl

theorem stop (w : Word) (k t : Nat) :
    Port.Stop (sender w) k t ↔ Port.FirstEmpty w k ∧ t=Binary.elapsed source w k :=
  Port.exactStop (loaded w) rfl

theorem external (w : Word) : (∃k t,Port.Stop (sender w) k t) ↔ Port.drains w := by
  constructor
  · rintro ⟨k,t,h⟩
    exact ⟨_,((stop _ _ _).mp h).1.2⟩
  intro h
  obtain ⟨k,a⟩ := Port.firstExists w h
  exact ⟨_,_,(stop w k _).mpr ⟨a,rfl⟩⟩

end Rule30.ForwardLoom.Bobbin.Stripe
