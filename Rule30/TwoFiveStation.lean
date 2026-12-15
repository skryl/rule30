import Rule30.TwoFiveDevice

/-!
One detector for any composition of five-state operations. The
guard proof only uses the successful shields and the total turn
count. An installation always has a length-only choice of padding.
-/
namespace Rule30.Two.Feedback.Five.Device
open Control Recurrent Recurrent.Line Packet Routing.Op
open Wall (place stripe)

def turns (d : Device) := d.cost+106
def delay (d : Device) := 2048*d.turns
def strip (d : Device) (k : Nat) := Dense.load d.tape (Seal.tape (Line.clock k stripe))

def seed (d : Device) (k : Nat) (s : State) : Row := fun i =>
  if i<0 then d.strip k i else if i<8 then (packet s).testBit i.toNat else false

def placed (d : Device) (k : Nat) (s : State) := place (d.seed k s) (d.turns+k)
def board (d : Device) := d.placed d.delay
def date (d : Device) := 13*(d.turns+d.delay)+4

def Clear (d : Device) (k : Nat) := Guard.Clear (d.strip k) d.turns k ∧ k%8=0

theorem start (d : Device) (k : Nat) (s : State) :
    d.Live (d.seed k s) (Seal.tape (Line.clock k stripe)) s := by
  refine ⟨fun i h => if_pos h,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

private theorem pins (d : Device) (k : Nat) :
    Pins (d.strip k) (19*d.turns+19*k) (Dense.load d.tape (Seal.tape ground)) := by
  have h := Dense.pins d.safe (Dense.pins Seal.safe (Pad.preserve_clock (command_word k stripe) 41))
  rw [show Seal.codes.length=65 by decide] at h
  rw [show 19*d.turns+19*k=19*d.tape.length+(19*65+(19*41+19*k)) by unfold turns cost;omega]
  exact h

private theorem tail (d : Device) :
    Tail (Dense.load d.tape (Seal.tape ground)) d.turns := by
  have h := Dense.tail d.safe (Dense.tail Seal.safe
    (clock_tail (y:=ground) (n:=0) (fun _ _ => rfl) 41))
  rw [show Seal.codes.length=65 by decide,
    show 0+41+65+d.tape.length=d.turns by unfold turns cost;omega] at h
  exact h

theorem exterior (d : Device) (k : Nat) : Pad.Fixed (d.strip k) (d.turns+k) := by
  have h := Dense.fixed d.safe (Dense.fixed Seal.safe (Pad.pull_clock (Parity.clock_tail_stripe k) 41))
  rw [show Seal.codes.length=65 by decide,
    show k+41+65+d.tape.length=d.turns+k by unfold turns cost;omega] at h
  exact h

theorem guarded (d : Device) : d.Clear d.delay :=
  ⟨Guard.far (pins _ _) (tail _) (by unfold delay turns;omega) (by unfold delay;omega),
    by unfold delay;omega⟩

theorem generous {d e : Device} (h : d.cost≤e.cost) : d.Clear e.delay :=
  ⟨Guard.far (pins _ _) (tail _) (by unfold delay turns;omega) (by unfold delay turns;omega),
    by unfold delay;omega⟩

theorem Live.pulse {d : Device} {k : Nat} {s : State} {x : Row}
    (g : d.Live x (Seal.tape (Line.clock k stripe)) s) (a : d.Clear k) (t : Nat) :
    detector.fires (Rule30.run (place x (d.turns+k)) t) ↔ t=13*(d.turns+k)+4 ∧ d.action s=0 := by
  by_cases e : t<13*d.turns
  · exact iff_of_false (a.1.silent g.base (by omega)) (by omega)
  have q := Seal.transfer (d.run g)
  rw [← frame_add,show d.tape.length+106=d.turns from rfl] at q
  have h : Rule30.run (place x (d.turns+k)) (13*d.turns) = place (frame x d.turns) k := by
    funext i
    unfold place frame
    rw [translate]
    congr 1
    omega
  rw [show t=13*d.turns+(t-13*d.turns) by omega,run_add,h,Five.finish q a.2]
  exact and_congr (by omega) (by simp)

theorem pulseAt {d : Device} {k : Nat} (s : State) (t : Nat) (a : d.Clear k) :
    detector.fires (Rule30.run (d.placed k s) t) ↔ t=13*(d.turns+k)+4 ∧ d.action s=0 :=
  Live.pulse (start d k s) a t

theorem pulse (d : Device) (s : State) (t : Nat) :
    detector.fires (Rule30.run (d.board s) t) ↔ t=d.date ∧ d.action s=0 :=
  pulseAt s t d.guarded

theorem eventually (d : Device) (s : State) :
    detector.eventually (d.board s) ↔ d.action s=0 := by
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem automaton {α : Type} (f : α → State → State) (w : List α) (s : State) (t : Nat) :
    detector.fires (Rule30.run ((stream f w).board s) t) ↔
    t=13*(2049*(10*w.length+106))+4 ∧ w.foldl (fun u a => f a u) s=0 := by
  rw [pulse,(trajectory f w s).2]
  unfold date delay turns
  rw [(trajectory f w s).1]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.Feedback.Five.Device
