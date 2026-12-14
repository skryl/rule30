import Rule30.CompassSpanMeasure

/-!
A single station, determined immediately after a pop, suffices
for a nonempty append. The station watches the first arrival of a
physical one or the first mismatch of two physical cells. It works
at ordinary ticks with no intermediate strobe schedule.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open Pulse (Word)
open CTS (Program)
open Race (opensAt)

theorem arrival {f : Race.Sensor} {x : Row} {r : Int} (h : Race.Exact f x r)
    (u t : Nat) : opensAt f x (r+u) t=true ↔ t=u := by
  rw [Race.firstTest]
  exact ⟨fun a => Race.firesUnique a (h _),fun e => e.symm ▸ h u⟩

namespace Binary
open Queue (panel install signals stop)

def distance (W m : Nat) := leading W*(2*m)

def write (B : Nat) (r : Int) (x : Row) (m t : Nat) :=
  opensAt Race.gate x (r+↑(distance (width x B) m)) t

theorem shift (p : Program) (j : Nat) (w v : Word) :
    distance (2*((panel p).P*Queue.launch j w)) (signals v)=
      (panel p).P*(2^(Queue.limit j w)*Queue.body v) := by
  rw [distance,binary,signals,Queue.twice,Nat.mul_assoc]

theorem station {p : Program} {j B : Nat} {w : Word}
    (h : covers (install p j w) B) (v : Word) (t : Nat) :
    write B (stop p) (install p j w) (signals v) t=true ↔
      t=(panel p).P*(2^(Queue.limit j w)*Queue.body v) := by
  rw [write,binaryWidth h,arrival (Race.queueGate p j w),shift]

theorem equivalent {p : Program} {j B : Nat} {w : Word}
    (h : covers (install p j w) B) (v : Word) (t : Nat) :
    write B (stop p) (install p j w) (signals v) ((panel p).P*t)=true ↔
      (panel p).Extend (install p j w) (signals v) t := by
  have z : 0<(panel p).P := Nat.lt_of_le_of_lt (Nat.zero_le _) (Queue.timely _)
  rw [station h,install,Queue.Panel.exactExtension]
  exact ⟨Nat.eq_of_mul_eq_mul_left z,fun e => congrArg ((panel p).P*·) e⟩

end Binary

namespace Hex
open Ring (row scale)
open Shuttle (Counts table)

def distance (W : Nat) (x : Row) : Option Counts → Nat
  | none => 0
  | some c => (leading W/128)*Timed.Hex.count x c

def write (B : Nat) (x : Row) (c : Option Counts) (t : Nat) :=
  opensAt Beam.trigger x (6+↑(distance (width x B) x c)) t

theorem shift (j : Nat) (w : Word) (c : Counts) :
    distance (64*Ring.launch j w) (row j w) (some c)=
      4*(scale (j+w.length)*Timed.Hex.count (row j w) c) := by
  rw [distance,hex,show 512*scale (j+w.length)/128=4*scale (j+w.length) by omega,
    Nat.mul_assoc]

theorem station {j B : Nat} {w : Word} (h : covers (row j w) B) (c : Counts) (t : Nat) :
    write B (row j w) (some c) t=true ↔
      t=4*(scale (j+w.length)*Timed.Hex.count (row j w) c) := by
  rw [write,hexWidth h,arrival (Race.ringGate j w),shift]

theorem equivalent {j B : Nat} {w : Word} (h : covers (row j w) B) (v : Word) (t : Nat) :
    write B (row j w) (table v) (32*t)=true ↔ Ring.Write (row j w) (Ring.table v) t := by
  rw [←Timed.Hex.equivalent]
  by_cases z : v=[]
  · rw [table,if_pos z,write,distance,arrival (Race.ringGate j w),Timed.Hex.write,
      decide_eq_true_eq];omega
  rw [Timed.Hex.matched j w z,table,if_neg z,station h];omega

end Hex
end Rule30.Rotor.Front.Pair.Compass.Span
