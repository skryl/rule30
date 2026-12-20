import Rule30.LampStopBorrowBellEighteenGuardTrial

/-!
A signed tape with nonnegative final count drives an infinite
18-tick pulse train on the zero branch alone. The western stock,
receiver position and report dates depend only on geometry.
An edit of the actual high-phase source chooses the corresponding
alternative result with precisely the remaining latency.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
open Bank (Boot Mark)
open Parity.Borrow (close)
open Rule30.LampStop.Borrow.Bell
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

def tape (x : Row) (T : Nat) (w : ListOf) (m : Nat) :=
  entry (Meter.mount x T (cap (chain m w))) (site T m w.length) (epoch T m w.length)
def firstDate (T m l : Nat) := date (epoch T m l)+21
def reports (x : Row) (u r : Nat) (b : Bool) :=
  ∀t,Fires (Rule30.run x t) ↔ (∃i : Nat,u+t=r+18*i) ∧ b=true

variable {x : Row} {z : Int} {u T L m : Nat} {b : Bool} {w : ListOf}

theorem report (h : Boot x T L b) (a : 0≤count w b) (l : 0<m) :
    reports (tape x T w m) 0 (firstDate T m w.length) (test w b) := by
  obtain ⟨q,r⟩ := across h m w a
  intro t
  rw [tape,alarm (Zero.pending r) q]
  simp only [firstDate,Nat.zero_add,test,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Nat.mul_eq_zero]
  have p : m=0 ∨ (count w b).toNat=0 ↔ count w b=0 := by omega
  rw [p]

theorem zero (h : Boot x T L b) (a : 0≤count w b) (l : 0<m) :
    reports (tape x T (close w) m) 0 (firstDate T m (close w).length)
      (decide (count w b=0)) := by
  have r := report (w:=close w) h (by rw [(Parity.Borrow.closed w b).1];exact a) l
  rwa [testClose] at r

theorem fixedWest (h : Boot x T L b) (a : 0≤count w b) (m : Nat) :
    Carrier.Alike (tape x T w m) (Eighteen.exterior (Eighteen.phase (firstDate T m w.length)))
      (Eighteen.radius (firstDate T m w.length)) := by
  obtain ⟨q,r⟩ := across h m w a
  exact west (Zero.pending r) q

theorem sameEast (x : Row) (T : Nat) (w : ListOf) (m : Nat) :
    Agree (home (tape x T w m) T w.length m) x 0 := by
  intro i l
  have a := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  change lane (Meter.mount x T (cap (chain m w)))
    (receiver (edge (site T m w.length) (epoch T m w.length)))
    (site T m w.length) (epoch T m w.length) (bias T w.length m+(-bias T w.length m+i))=x i
  rw [Int.add_neg_cancel_left,lane,Port.mount,Drive.board,
    if_neg (by unfold Guard.west site;omega),line,if_neg (by unfold site;omega),
    Meter.mount,if_neg (by omega)]

theorem cause (h : Mark x T u L z b) (d : Bool) (a : 0≤count w b) (q : 0≤count w d)
    (l : 0<m) :
    reports (trial (tape x T w m) u (pin z u (bias T w.length m)) d)
      u (firstDate T m w.length) (test w d) := by
  have c : 12∣T := by have := h.boot.2.1;unfold Station.Beats at this;omega
  have f := ahead T m w.length
  obtain ⟨s,k,v,e,r⟩ := choose c f.1
  have g := h.early
  have p := h.place
  obtain ⟨j,t⟩ := across h.boot m w a
  have d0 := sentAt (m:=m) h q v r.aligned r.early
  intro i
  have z0 := reroute r (Zero.pending t) j (by omega) (by omega) d0 i
  refine z0.trans ?_
  simp only [firstDate,test,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Nat.mul_eq_zero]
  have a1 : m=0 ∨ (count w d).toNat=0 ↔ count w d=0 := by omega
  rw [a1]

theorem live (h : Mark x T u L z b) (a : ∀d,0≤count w d) (l : 0<m) :
    let row := tape x T w m
    let i := pin z u (bias T w.length m)
    let r := firstDate T m w.length
    Rule30.run row u i=b ∧ reports row 0 r (test w b) ∧
    ∀d,trial row u i d i=d ∧ (∀j,j≠i → trial row u i d j=Rule30.run row u j) ∧
      reports (trial row u i d) u r (test w d) := by
  have p := h.place
  refine ⟨?_,report h.boot (a _) l,?_⟩
  · have e := sameEast x T w m |>.front u (z+6) (by omega)
    rw [home,focus,view,Ruler.frame,show -(bias T w.length m)+(z+6)+↑u=
        pin z u (bias T w.length m) by unfold pin;omega] at e
    exact e.trans h.raw
  intro d
  exact ⟨if_pos rfl,fun _ r=>if_neg r,cause h d (a _) (a _) l⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
