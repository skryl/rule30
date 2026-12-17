import Rule30.BobbinSeamOrigins

/-! Exact physical periods at every positive rank, including times between clock ticks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


theorem tailRepeats {z : Row} {d : Int} (e : ∀ i>d,Ruler.frame z t i=z i) (k : Nat) :
    ∀ i>d,Ruler.frame z (k*t) i=z i := by
  induction k with
  | zero => rw [Nat.zero_mul,Ruler.origin];intros;rfl
  | succ k ih =>
    rw [Nat.succ_mul,Ruler.add]
    have r : ∀ i≥d+1,Ruler.frame z (k*t) i=z i := fun i h => ih i (by omega)
    exact fun i h => (Ruler.same r t i (by omega)).trans (e i h)

theorem rawPeriod (c : Queue.Fast.Clock) (q : Nat) (b : c.P=2^q)
    (n : Nat) (j : Nat) (a : 0<j) (t : Nat) :
    (∀ i>c.tap j, Ruler.frame (c.row n) t i=c.row n i) ↔ c.P*2^j ∣ t := by
  constructor
  · intro h
    have claim (m : Nat) (l : m≤q) (d : 2^m∣t) : 2^m*2^j∣t := by
      obtain ⟨k,e⟩ := d
      have r := tailRepeats h (2^(q-m))
      have w : 2^(q-m)*t=c.P*k := by
        rw [e,b,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel l]
      rw [w,←c.add] at r
      have v : 2^j∣k := (c.period n k j).mp ((c.band ..).mpr fun _ a _ => r _ a)
      rw [e]
      exact Nat.mul_dvd_mul_left _ v
    have f (m : Nat) (l : m≤q) : 2^m∣t := by
      induction m with
      | zero => simp
      | succ m ih =>
        have z := claim m (by omega) (ih (by omega))
        rw [←Nat.pow_add] at z
        exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) z
    rw [b]
    exact claim q (Nat.le_refl _) (f q (Nat.le_refl _))
  rintro ⟨k,rfl⟩
  rw [Nat.mul_assoc,←c.add]
  exact c.periodic _ _ _

def frame (t : Nat) : Row := fun i => run (Hinge.row A u) t
    ((Hinge.rig A u).point (Hinge.date A u 0+t) i)

theorem onGrid (e : Hinge.date A u 0+t=(Hinge.rig A u).rate*n) :
    frame A u t=(Hinge.rig A u).baseClock.row n := by
  funext i
  rw [frame,Hinge.origin,←run_add,e,Board.physical]
  rfl

theorem moves (t s : Nat) : frame A u (t+s)=Ruler.frame (frame A u t) s := by
  funext i
  let a : Int := ↑(Hinge.date A u 0+t)-(Hinge.rig A u).shift
  have h : frame A u t=Copper.place (run (Hinge.row A u) t) a := by
    funext j
    rw [frame,Copper.place,Board.point]
    unfold a
    congr 1;omega
  rw [h,Ruler.frame,Copper.translate,frame,run_add,Board.point]
  unfold a
  congr 1;omega

theorem atDate (a : Hinge.active A u i) :
    Hinge.date A u i=(Hinge.rig A u).rate*age i (line source (A.input u) i) := by
  exact congrArg ((Hinge.rig A u).rate*·)
    (Queue.Binary.reaches ((Hinge.rig A u).initialAge _) a).2.1

theorem atTime (a : Hinge.active A u i) :
    frame A u (Hinge.time A u i)=Hinge.view A u i := by
  funext z
  rw [frame,←when _ _ a]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
