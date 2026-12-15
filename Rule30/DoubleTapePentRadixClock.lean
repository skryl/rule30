import Rule30.DoubleTapePentRadixFifoTag
import Rule30.DoubleTapePentPulse

/-!
A periodic column that changes its period when the live queue empties.
Two labels represent an empty queue. Exchange them once per cycle.
The other three labels and both pending pins retain their exact meanings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
open Two.Feedback Control Routing.Op
open Five.Device (key)
set_option Elab.async false

private abbrev rot := Five.Latch.Once.rotate

def route : Bool → Block → Five.Device
  | false,.empty => rot.seq ((key 6).seq ((key 5).seq (key 4)))
  | false,.zero => rot.seq ((key 4).seq ((key 2).seq (rot.seq rot)))
  | false,.one => (key 7).seq ((key 0).seq (rot.seq (key 4)))
  | false,.both => Fifo.route .both
  | true,.empty => (key 8).seq ((key 5).seq ((key 0).seq rot))
  | true,.zero => (key 2).seq ((key 7).seq (rot.seq (key 0)))
  | true,.one => rot.seq ((key 0).seq ((key 8).seq (key 0)))
  | true,.both => rot.seq (rot.seq ((key 2).seq ((key 0).seq rot)))

def gate (m : Bool) (r : Block) : Loop := ⟨device.seq (route m r)⟩
def marker (b : Bool) : State := if b then 3 else 0
def mark (p : Cycle) (i : Nat) := decide (p.size ∣ i+1)
def turn (p : Cycle) (i : Nat) := decide (i/p.size%2=1)
def stream (p : Cycle) : Stream := fun i => gate (mark p i) (p.rulesAt i)
def state (p : Cycle) (q : State) := Stream.state (stream p) q
def board (p : Cycle) (q : State) := Stream.input (stream p) q
def sample (p : Cycle) (q : State) := PeriodTest.sample (stream p) q
def encode (p : Cycle) := Stream.compile (stream p) 0 p.size Cycle.initial

theorem cost (m : Bool) (r : Block) : (route m r).cost=7 := by
  cases m <;> cases r <;> rfl

theorem exact_cost (m : Bool) (r : Block) : (gate m r).device.cost=10 := by
  cases m <;> cases r <;> rfl

theorem regular (p : Cycle) : Flash.Regular 10 (stream p) := fun _ => exact_cost _ _

theorem marked (p : Cycle) (i : Nat) : mark p (i+p.size)=mark p i := by
  simp only [mark,show i+p.size+1=i+1+p.size by omega]
  exact decide_eq_decide.mpr (Nat.dvd_add_iff_left (Nat.dvd_refl p.size)).symm

theorem repeats (p : Cycle) : Stream.Repeats (stream p) 0 p.size := by
  refine ⟨p.positive,fun i _ => ?_⟩
  have e : p.index (i+p.size)=p.index i := Fin.ext (Nat.add_mod_right _ _)
  rw [stream,stream,marked,Cycle.rulesAt,Cycle.rulesAt,e]

theorem built (p : Cycle) (q : Block) :
    (encode p).row q.bits=board p q.phase := by
  rw [encode,(repeats p).built]
  cases q <;> rfl

theorem budget (p : Cycle) (q : Block) :
    let t := 6566*p.size
    ((encode p).data q.bits).length+(encode p).left.bits.length≤46+t+2^(2*t) := by
  have e := Stream.budget (stream p) 0 p.size Cycle.initial q.bits
  dsimp only at e
  rw [(regular p).clock,Nat.zero_add,show Flash.period 10=6566 by rfl] at e
  rw [show 2+6566*p.size+44=46+6566*p.size by omega] at e
  exact e

theorem tick (p : Cycle) (i : Nat) : turn p (i+1)=(turn p i ^^ mark p i) := by
  rw [turn,turn,Nat.succ_div,mark]
  by_cases e : p.size∣i+1
  · rw [if_pos e,decide_eq_true e]
    by_cases j : i/p.size%2=1 <;> simp [j] <;> omega
  rw [if_neg e,decide_eq_false e,Nat.add_zero,Bool.xor_false]

theorem switched (p : Cycle) (i : Nat) : turn p (i+p.size)=(!turn p i) := by
  rw [turn,turn,Nat.add_div_right i p.positive]
  by_cases j : i/p.size%2=1 <;> simp [j] <;> omega

theorem marker_zero (b : Bool) : marker b=0 ↔ b=false := by cases b <;> decide

theorem gate_marker (m : Bool) (r : Block) (b : Bool) :
    (gate m r).next (marker b)=marker (b ^^ m) := by
  cases m <;> cases r <;> cases b <;> rfl

def Represents (q : Block) (s : State) : Prop :=
  if q=.empty then ∃ b,s=marker b else s=q.phase

variable {b : Bool} {q : Block} {s : State} {p : Cycle} {i : Nat}

theorem Represents.ordinary (q : Block) : Represents q q.phase := by
  cases q
  · exact ⟨false,rfl⟩
  all_goals exact rfl

theorem Represents.next (h : Represents q s) (m : Bool) (r : Block) :
    Represents (r.step q) ((gate m r).next s) := by
  cases q
  · obtain ⟨b,rfl⟩ := h
    exact ⟨_,gate_marker m r b⟩
  · have e : s=Block.zero.phase := h
    subst s
    exact ⟨m,by cases m <;> cases r <;> rfl⟩
  · have e : s=Block.one.phase := h
    subst s
    have a : (gate m r).next Block.one.phase=r.phase := by cases m <;> cases r <;> rfl
    rw [a]
    exact ordinary r
  have e : s=Block.both.phase := h
  subst s
  exact (show (gate m r).next Block.both.phase=Block.one.phase by cases m <;> cases r <;> rfl)

theorem represents (p : Cycle) (q : Block) (i : Nat) :
    Represents (p.queue q i) (state p q.phase i) := by
  induction i with
  | zero => exact Represents.ordinary q
  | succ i ih =>
    rw [Cycle.queue]
    exact ih.next (mark p i) (p.rulesAt i)

theorem step (p : Cycle) (s : State) (i : Nat) :
    state p s (i+1)=(gate (mark p i) (p.rulesAt i)).next (state p s i) := rfl

theorem on_marker (h : state p s i=marker b) (n : Nat) :
    state p s (i+n)=marker (b ^^ turn p i ^^ turn p (i+n)) := by
  induction n with
  | zero => rw [Nat.add_zero,h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  | succ n ih =>
    rw [←Nat.add_assoc,step,ih,gate_marker,tick,←Bool.xor_assoc]

theorem opposite (h : state p s i=marker b) :
    state p s (i+p.size)=marker (!b) := by
  rw [on_marker h,switched]
  congr 1
  cases b <;> cases turn p i <;> rfl

theorem live (p : Cycle) (s : State) (i : Nat) :
    Stream.Ready (stream p) i (run (board p s) (6566*i)) (state p s i) := by
  have h := (Stream.execute (stream p) s i).1
  rw [(regular p).clock] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
