import Rule30.TrackSingletonHeader

/-! Selected admission. One k and a receiver distance are parameters
of the installation. The alarm predicate itself watches site 73 at
all times. Prior and future visits still use the same reader. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false


variable (q : Clock) (P w : Word) (k n : Nat)

def port := Landing.board (sender q w) (rank k) (tick q P w k) n

theorem placed :
    Welcome.attached (port q P w k n) ∧
    (Welcome.seen (port q P w k n) ↔ lamp q P w k (sender q w).x) ∧
    (Welcome.seen (port q P w k n) ↔ Solo.Gate.heard (port q P w k n)) ∧
    (Welcome.seen (port q P w k n) → Welcome.Arrival (port q P w k n)
      (Welcome.arrival (tick q P w k) n)) ∧
    (¬Welcome.seen (port q P w k n) → Welcome.quiet (port q P w k n)) := by
  have s := Welcome.selected (Landing.source (sender q w) (rank k) (tick q P w k) n)
    (tick q P w k) n
  refine ⟨s.1,s.2.1.trans ?_,s.2.1,s.2.2.2⟩
  apply Iff.trans (Landing.read (sender q w) (rank k) (tick q P w k) n)
  have f : (sender q w).tap (rank k)=q.tap (rank k) :=
    Queue.Flare.Focus.location q _ _
  rw [f]
  exact (scene ..).symm

theorem admission :
    Welcome.seen (port q P w k n) ↔ contact q k (queue P w k)=false :=
  (placed ..).2.1.trans (physical ..)

def mount := Landing.clock (sender (base P) w) (rank k) (tick (base P) P w k) n
    (Queue.Flare.Focus.orderOf (raw P)) ((senderPeriod ..).trans (power P))

theorem retained : equipped (base P) P w (mount P w k n) := by
  have f := literal P w
  have g (c : Clock) (j t n r : Nat) (h : c.P=2^r) :
      (Landing.clock c j t n r h).E=c.E := rfl
  exact ⟨(g _ _ _ _ _ _).trans f.1,Landing.loaded _ _ _ _ _ _ f.2⟩

theorem mountSite :
    Welcome.seen (mount P w k n).x ↔ contact (base P) k (queue P w k)=false :=
  admission (base P) P w k n

theorem placedRank :
    (mount P w k n).tap (rank k)+↑(tick (base P) P w k)=Solo.Gate.port (tick (base P) P w k) n := by
  rw [mount,Landing.address,Solo.Gate.entry,Int.sub_add_cancel]

theorem every (j : Nat) (e : queue P w j≠[]) :
    let q := base P
    let c := mount P w k n
    let x := c.row (elapsed q P w j)
    let s := wait q j c (Queue.Fast.shape (Shape.table P)) (queue P w j).length x
    0<s ∧ elapsed q P w j+s=elapsed q P w (j+1) :=
  prior _ _ _ _ _ (retained P w k n).1 (retained P w k n).2 e

end Rule30.TrackSingleton
