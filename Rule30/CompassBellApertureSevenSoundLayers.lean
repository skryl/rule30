import Rule30.CompassBellApertureSevenSoundCopies
import Rule30.WatchHeadCanalLayersReport

/-! A fixed cyclic tag program can cause the oscillator to break
after arbitrarily many actual unmarked generations. Installation
selects one test, using the structure of the raw input. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Layers
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Tower.Sentry
open Canal.Latch
open scoped Classical
open Landing (InputAt Strike)

def raw (d : Nat) (w : Word) := Parity.Layers.stack d (Parity.tape w)
def row (m : Nat) (v : Word) := (Parity.Layers.code (13*m)).row v
def time (v : Word) := (Parity.Layers.slot 0 v).time
def atPin (m : Nat) (v : Word) := Landing.pin (time v) m

private theorem lengthPath {p : CTS.Program} {c : Queue.Fast.Clock} (g : c.Enabled p)
    {s : CTS.Config p} {u k t : Nat} (q : c.State s u) (h : Scan.Path p c u k t) :
    u+k≤t := by
  induction h generalizing s with
  | ready => omega
  | step a _ ih =>
    obtain ⟨r,d⟩ := (c.transition g q).2 _ a
    have z := ih d
    omega

variable (m d : Nat) (w : Word)

theorem install : InputAt (row m (raw d w)) (time (raw d w)) m (Parity.parity w) := by
  rw [row,Parity.Layers.installed]
  exact (Parity.Layers.slot (13*m) _).input (Parity.Layers.timed d w) (Parity.Layers.sufficient d w)

theorem many :
    let v := raw d w
    d≤Parity.tally (Parity.initial v) (Parity.Layers.count v-1) ∧
    d<Parity.Layers.count v ∧ Parity.Layers.count v≤Parity.Layers.ticks v ∧ Parity.Layers.ticks v≤time v := by
  have z := Parity.Layers.long d w
  have f : d≤d*(Parity.tape w).length := Nat.le_mul_of_pos_right _ (by rw [Parity.width];omega)
  have p := lengthPath (Parity.Layers.table 0 (raw d w)) ((Parity.Layers.reader 0 (raw d w)).start rfl) (Parity.Layers.real 0 d w)
  simp only [raw]
  rw [(Parity.Layers.before d w).2.2]
  refine ⟨by omega,by omega,?_,?_⟩
  · simpa using p
  rw [time,Slot.time,power]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem decision :
    let v := raw d w
    let x := row m v
    (∀ i<Parity.Layers.count v,¬Parity.Layers.report (13*m) v i) ∧
    (alarmBit.eventually x ↔ Parity.Layers.report (13*m) v (Parity.Layers.count v)) ∧
    (Failed x ↔ ∃ i,Parity.Layers.report (13*m) v i) ∧
    ((∃ i,Request (run x i)) ↔ Parity.marked v) := by
  have q := Landing.exact (install m d w)
  have r := Parity.Layers.qualified (13*m) d w
  exact ⟨r.1,q.1.trans r.2.1.symm,q.2.1.trans
    (((Parity.Layers.exact (13*m) d w).trans (Parity.Layers.source d w)).symm.trans r.2.2),
    q.2.2.trans (Parity.Layers.source d w).symm⟩

theorem oscillator (j : Nat) :
    let v := raw d w
    let x := view (row m v) j
    if Parity.marked v then Strike x (time v) (m+j) else Ongoing x := by
  dsimp only
  split
  · rename_i h
    have e := Landing.aligned (install m d w) j
    rw [(Parity.Layers.source d w).mp h] at e
    exact Landing.strike e
  rename_i h
  have e := Landing.aligned (install m d w) j
  rw [Bool.eq_false_iff.mpr (fun g => h ((Parity.Layers.source d w).mpr g))] at e
  exact Landing.ongoing e

theorem delivered :
    let v := raw d w
    let x := row m v
    let s := Parity.Layers.slot (13*m) v
    let c := Parity.Layers.reader (13*m) v
    c.tap (s.j+1)=s.pin ∧ c.row s.u s.pin=Parity.parity w ∧
    run x (time v) (Landing.base (time v) m+31)=Parity.parity w ∧
    (∀ b j,alarmBit.eventually (view (Landing.copy x (time v) m b) j) ↔ b=true) := by
  have h := Parity.Layers.tap (13*m) d w
  exact ⟨h.1,h.2.1,h.2.2,Landing.downstream (install m d w)⟩

theorem delay :
    let v := raw d w
    let x := row m v
    (∀ i≤time v,face (run x i)=beat i) ∧
    (∀ i≤d,Ticks (run x (13*i)) ∧ run x (13*i) 4=true) := by
  have z := many d w
  have h := install m d w
  have l : 13*d<atPin m (raw d w) := by
    unfold atPin Landing.pin Landing.count; omega
  have a := (Landing.times (time (raw d w)) m).2.2.2.2
  cases e : Parity.parity w
  · rw [e] at h
    have r := Landing.ongoing h
    exact ⟨fun i _ => r.same i, fun i _ => by
      have v := (r.same.cadence (13*i)).mpr (by omega)
      exact ⟨v,r.high _ v⟩⟩
  rw [e] at h
  have r := Landing.strike h
  unfold atPin at l
  exact ⟨fun i g => r.first.before _ (by omega),fun i g => by
    have v := (r.first.cadence (13*i) (by omega)).mpr (by omega)
    exact ⟨v,r.earlier _ (by omega) v⟩⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Layers
