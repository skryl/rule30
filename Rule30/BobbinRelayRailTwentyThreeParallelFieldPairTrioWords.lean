import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioPhysical

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Concatenating counted records yields a fixed panel with an
exact, data-dependent pulse gain. The panel uses the same
initial word for every old marker and count.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Words

def material : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => counted b (material w s)

def target : List Bool → Mode → Mode
  | [],a => a
  | b::w,a => target w (change (!b) a)

def total : List Bool → Mode → Nat
  | [],_ => 0
  | b::w,a => 14+price (change (!b) a)+total w (change (!b) a)

theorem panel (w : List Bool) (a : Mode) :
    Panel (token a) (token (target w a)) (material w) (260*w.length) (total w a) := by
  induction w generalizing a with
  | nil =>
    refine ⟨fun _ _ => rfl,fun s => ?_,fun {_ _ _ _} h _ => h,fun {_ _ _} _ h _ => ⟨rfl,h⟩⟩
    funext i
    simp [material,drop]
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,target,total]
    exact (countRoute b a).follow (ih _)

variable {a : Mode} {w : List Bool}

theorem inside (hn : 2≤n) (h : State x n i a) (d : drop x n=material w s) :
    State x (n+260*w.length) (i+total w a) (target w a) := by
  have f := panel w a
  have t : drop (steps x (12*i)) n=material w (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.initial,d,f.shift]
  have u : Mark (steps x (12*i)) n (token a) := by rw [←representation];exact h.launch
  obtain ⟨g,y⟩ := f.issue hn u t
  have e := f.through h.initial t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from e,Nat.add_comm i,←append_train]
  · rw [Nat.mul_add,steps_add,representation]
    exact y

def setup (w : List Bool) (p : Nat) (s : Tape) := material w (reserve p s)

theorem receive (hn : 2≤n) (h : State x n i a) (d : drop x n=setup w k s)
    (f : i+total w a=k+j) :
    State (steps x (12*k)) (n+260*w.length) j (target w a) ∧
    drop (steps x (12*k)) (n+260*w.length)=s := by
  rw [setup] at d
  have g := inside hn h d
  rw [f] at g
  have q : trace (steps x (12*k)) (n+260*w.length) (12*k)=stack k := g.initial.split.1
  exact ⟨g.delay,by rw [Repeat.before,q,(panel w a).after d,reserve,Repeat.packed]⟩

def mode (b : Bool) : Mode := if b then 1 else 0

theorem connector : State x n i (mode b) ↔ Running x n i b := by
  cases b
  · exact ⟨fun h => ⟨h.initial,h.launch⟩,fun h => ⟨h.pulses,h.mark⟩⟩
  · exact ⟨fun h => ⟨h.initial,h.launch⟩,fun h => ⟨h.pulses,h.mark⟩⟩

end Words

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
