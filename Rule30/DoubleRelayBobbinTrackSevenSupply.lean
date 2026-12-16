import Rule30.DoubleRelayBobbinTrackSevenAlarm
import Rule30.DoubleRelayBobbinTrackLatchSpanResult

/-! One delay per installation type and no input-dependent offset.
Only site 160 and the three adjacent data probes feature in the external
delivery condition. The two orbits still need a physical connection. -/
namespace Rule30.TrackChime.Seven
open DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 900000

variable {P v : Word} {lit : Bool} {x : Row} {H : Prop} {k : Nat}

def delay (lit : Bool) (k : Nat) := (if lit then 16777215 else 0) + round*k

theorem phase (lit : Bool) (k : Nat) : delay lit k%7=0 := by
  unfold delay round
  cases lit <;> simp <;> omega

theorem grid (t : Bell.Tuned P) (h : Emitter P v H) (lit : Bool) (k i : Nat) :
    ∃n,date n=Span.arrival P v lit (delay lit k) i := by
  have m : (Rotor.Front.Pair.Compass.Queue.panel (Span.program P)).P%4194304=0 := by
    rw [Span.clock_size P t,show 192*P.length+284=22+(192*P.length+262) by omega,
      Nat.pow_add,show 2^22=4194304 from rfl]
    omega
  have a : TrackClock.strobes (Span.program P) (Span.tape v) i%4194304=0 := by
    rw [TrackClock.strobes,ForwardLoom.Spur.Walker.time,Nat.mul_mod,m,Nat.zero_mul]
  refine ⟨Span.arrival P v lit (delay lit k) i/4194304,?_⟩
  rw [date]
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  unfold Span.arrival delay round
  cases lit
  · simp only [Bool.false_eq_true,↓reduceIte]
    omega
  simp only [↓reduceIte]
  rw [TrackOrigin.date (Span.live h i),TrackOrigin.age,TrackOrigin.scale]
  have prod (r : Nat) {w : Nat} (b : w%4194304=0) : r*w%4194304=0 := by
    rw [Nat.mul_mod,b,Nat.mul_zero]
  have left := prod (Rotor.Front.Pair.Compass.Queue.launch 0 (Span.tape v))
    (prod (2^((Span.tape v).length+1)) m)
  rw [Nat.mul_comm (Rotor.Front.Pair.Compass.Queue.launch _ _)] at left
  have right := prod (2^((Span.tape v).length+1)) a
  omega

def Supplies (P v : Word) (lit : Bool) (k : Nat) (x : Row) :=
  ∀n j,j<3 → Gate.asked x (4*n+j) →
    (Trio.bit x (4*n+j)=true ↔ Span.pulses P v lit (delay lit k) (date n))

theorem convert (t : Bell.Tuned P) (h : Emitter P v H) (g : Armed x)
    (e : Supplies P v lit k x) :
    ∃u,agrees x u ∧ trace u=Span.pulses P v lit (delay lit k) := by
  classical
  let u (i : Nat) := decide (Span.pulses P v lit (delay lit k) (date i))
  have b : repeated x u := by
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  refine ⟨u,enough g b,?_⟩
  funext z
  apply propext
  constructor
  · rintro ⟨n,p,rfl⟩
    exact of_decide_eq_true p
  rintro ⟨i,r,rfl⟩
  obtain ⟨n,p⟩ := grid t h lit k i
  exact ⟨n,decide_eq_true ⟨i,r,p.symm⟩,p⟩

theorem conditional (t : Bell.Tuned P) (h : Emitter P v H) (g : Armed x)
    (e : Supplies P v lit k x) (dense : Bool) :
    ((∃z,test count dense x z) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15163)) ↔ H) := by
  obtain ⟨u,b,p⟩ := convert t h g e
  rw [alarm g b,forever g b,p,Span.lock_iff t h lit (phase lit k)]
  exact ⟨Iff.rfl,Iff.rfl⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem script (g : Armed x) (e : Supplies Script.P (Script.word q s) lit k x)
    (dense : Bool) :
    (∃z,test count dense x z) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional Bell.tuned (Script.correct q s) g e dense).1

end Rule30.TrackChime.Seven
