import Rule30.DoubleRelayBobbinTrackQuietSpareProbe
import Rule30.WatchHeadCanalWelcomeResult

/-! Site 73 on a single common Steer installation. The delay and
port index fix all cells west of the literals. The choice of truth
table is made by raw bits above the gap. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def Output (x : Row) (m n : Nat) (b : Bool) :=
  (Welcome.seen x ↔ b=true) ∧
  (b=true → Welcome.Arrival x (Welcome.arrival (duration m) n)) ∧
  (b=false → Welcome.quiet x)

variable {x : Row} {m n : Nat} {b : Bool}

theorem Slot.station (h : Slot x (entry m n) m b) :
    Output (mount m n x) m n (pulse x (entry m n) m b) := by
  have g := h.result
  rw [atRay,show entry m n+↑(duration m)+0=Solo.Gate.port (duration m) n by
    unfold entry Solo.Gate.entry;omega] at g
  rw [h.shield.same]
  obtain ⟨e,p,q⟩ := (Welcome.selected x (duration m) n).2.2
  rw [g,Bool.not_eq_false'] at e
  exact ⟨e,fun a => p (e.mpr a),fun d => q (fun f => Bool.false_ne_true (d.symm.trans (e.mp f)))⟩

theorem Ready.station (h : Ready x (entry m n) m b) :
    Output (mount m n x) m n b := by
  have s : Slot x (entry m n) m b := ⟨h.lower,h.neighbor,h.data,h.blank⟩
  have e := s.station
  rw [pulse,vote,h.mark] at e
  cases b <;> simpa using e

variable (m n : Nat) (b u v w : Bool) (z : Row)

def place := entry m n+↑(distance m)

def strip : Row := fun i =>
  if i<place m n then decide (i=entry m n) || (decide (i=entry m n+2) && b)
  else if i=place m n then u else if i=place m n+1 then v else if i=place m n+2 then w else z i

def device := mount m n (strip m n b u v w z)

theorem valid : Slot (strip m n b u v w z) (entry m n) m b := by
  have e : entry m n+2<place m n := by unfold place distance;omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [strip,if_pos (by omega),decide_eq_true rfl];rfl
  · rw [strip,if_pos (by omega),decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  · rw [strip,if_pos e,decide_eq_false (by omega),decide_eq_true rfl];simp
  intro i l d
  rw [strip,if_pos (show i<place m n from d),decide_eq_false (by omega),decide_eq_false (by omega)]
  rfl

theorem values : strip m n b u v w z (place m n)=u ∧
    strip m n b u v w z (place m n+1)=v ∧ strip m n b u v w z (place m n+2)=w := by
  simp only [strip]
  refine ⟨?_,?_,?_⟩ <;> repeat first | rfl | omega | split

theorem station : Output (device m n b u v w z) m n (vote b u v w) := by
  have h := (valid m n b u v w z).station
  obtain ⟨l,c,r⟩ := values m n b u v w z
  unfold place at l c r
  rwa [pulse,l,c,r] at h

theorem control : Output (device m n b u false false z) m n (b && u) := by
  have h := station m n b u false false z
  cases b <;> simpa [vote] using h

theorem equal : Output (device m n b u true w z) m n (b == u) := by
  have h := station m n b u true w z
  cases b <;> cases u <;> simpa [vote] using h

theorem choice (b' u' v' w' : Bool) (i : Int)
    (p : i≠entry m n+2 ∨ b=b') (q : i≠place m n ∨ u=u')
    (r : i≠place m n+1 ∨ v=v') (s : i≠place m n+2 ∨ w=w') :
    device m n b u v w z i=device m n b' u' v' w' z i := by
  simp only [device,mount,strip]
  split
  next => rfl
  split
  · by_cases d : i=entry m n+2
    · rw [p.resolve_left (by simp [d])]
    simp [d]
  split
  next d => exact q.resolve_left (by simp [d])
  split
  next d => exact r.resolve_left (by simp [d])
  split
  next d => exact s.resolve_left (by simp [d])
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
