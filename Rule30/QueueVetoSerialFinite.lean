import Rule30.QueueVetoSerialPort

/-! Fixed backgrounds and a fixed untimed two-zero detector. At
each finite depth, earlier windows remain real and the terminal
reports exactly the next command chosen by the construction. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open Rotor.Front.Pair.Compass.Queue.Flare

namespace Setup

variable (a : Setup) (n : Nat)

def patch := Terminal.build (a.stage n).deck a.p a.w (a.index n) (a.stage n).limit
def translated := Terminal.δ (a.stage n).deck a.p a.w (a.index n) (a.stage n).limit
def finalDeck := Terminal.finalDeck (a.stage n).deck a.p a.w (a.index n) (a.stage n).limit
def time := Terminal.t (a.stage n).deck a.p a.w (a.index n) (a.stage n).limit
def address := place (a.time n) (a.time n)

theorem moved (u : Nat) (i : Int) :
    run (a.finalDeck n).x u i=run (a.patch n) u (i+a.translated n) :=
  Terminal.literal _ _ _ _ _ _ _

theorem started : (a.stage n).deck.Extends (a.index n) (a.finalDeck n) :=
  Terminal.extension ..

theorem atEnd : (a.finalDeck n).At a.w :=
  (a.started n).loaded (a.rankAfter _).2.1 (a.prepared _)

theorem addressEq :
    a.address n=(a.finalDeck n).axis (a.index n)+a.translated n+↑(a.time n) := by
  have h := Terminal.lineUp (a.stage n).deck a.p a.w (a.index n) (a.stage n).limit
  have z : (a.finalDeck n).axis (a.index n)=(a.stage n).deck.axis (a.index n) := by
    rw [Deck.axis,Deck.axis,(a.started n).2,((a.started n).taps _ (Nat.le_refl _)).1]
  rw [z,translated,h]
  change _=a.address n-↑(a.time n)+↑(a.time n)
  omega

theorem decision :
    let u := Carry.Reader.walk a.p (a.finalDeck n).c (a.w.length+a.index n)
    1+32*readAt u<a.time n ∧
      run (a.patch n) (a.time n) (a.address n)=Carry.Reader.head (a.finalDeck n).c u :=
  Terminal.decision _ _ _ _ _ (a.prepared _) (a.rankAfter _).2.1 (a.live _)

theorem vetoed :
    Column.detects (veto (a.patch n) (a.time n) (a.address n)) ↔ ¬Column.detects (a.patch n) :=
  Terminal.vetoed ..

theorem signal : Column.detects (a.patch n) ↔ a.positive n :=
  Terminal.detects _ _ _ _ _ (a.prepared _) (a.live _)

theorem firstBreak (t : Nat) :
    Column.Heartbeat.breaks (a.patch n) t ↔ a.positive n ∧ deadline (a.time n)=t :=
  Terminal.moment _ _ _ _ _ (a.prepared _) (a.live _) _

theorem reserved : Preserves (a.finalDeck n).x (a.stage n).deck.x (a.stage n).limit := by
  intro j l
  exact (a.started n).1 j (Int.le_trans (a.rankAfter _).2.2 l)

theorem original : a.b.Extends (a.index 0) (a.finalDeck n) :=
  (a.chain (Nat.zero_le n)).1.trans (a.started n) (a.order (Nat.zero_le n)).2

theorem western : Base (a.patch n) 13 51 := Terminal.west _ _ _ _ _

theorem eastern {e : Int} (z : Rightmost a.b.x (fun _ => false) e) (d : -884-(a.L:Int)≤e) :
    Rightmost (a.patch n) (fun _ => false) (e+a.translated n) := by
  have h : a.b.axis (a.index 0)≤e := Int.le_trans (a.rankAfter (a.stage 0)).2.2 d
  have f (j : Int) (l : e≤j) : a.patch n (j+a.translated n)=a.b.x j :=
    (a.moved n 0 j).symm.trans ((a.original n).1 _ (Int.le_trans h l))
  refine ⟨by rw [f _ (by omega)];exact z.1,?_⟩
  intro i l
  rw [←Int.sub_add_cancel i (a.translated n),f _ (by omega)]
  exact z.2 _ (by omega)

theorem historical {i : Nat} (l : i<n) : a.Receipt (a.finalDeck n) i := by
  have g := (a.chain (Nat.le_of_lt l)).1.trans (a.started n) (a.order (Nat.le_of_lt l)).2
  have u := (a.order (Nat.succ_le_of_lt l)).1
  exact a.join g (((a.reserved n).shrink (Nat.le_trans (a.horizon _) u)).copy (a.past l))

theorem following {i : Nat} (l : i<n) :
    finish (a.startAt i) (a.heightAt i)<a.time n :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (a.horizon _) (a.order (Nat.succ_le_of_lt l)).1) (Terminal.date ..)

end Setup

end Rule30.QueueVeto.Serial
