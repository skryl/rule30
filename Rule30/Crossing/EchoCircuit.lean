import Rule30.Crossing.EchoForever

/-!
An arbitrary two-bit transition can run indefinitely on one orbit.
The same periodic tail works for all four settings of the input and
for both single-site substitutions on any round.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Path (State)

def circuit (f : Map) (s : Pair) := put s (field (block f))

def cycle (f : Map) (s : Pair) : Nat → Pair
  | 0 => s
  | n+1 => f (cycle f s n)

def Running (f : Map) (x : Row) (s : Pair) :=
  Same x (field (block f)) 0 ∧ State x s

variable {x : Row} {s : Pair} {f : Map}

theorem positive (f : Map) : 0 < (block f).length := by rw [block_length];decide

theorem fixed_background (f : Map) :
    ∃ a d : Nat, 0 < d ∧ ∀ s : Pair,
      (∀ i : Int, i ≤ -(a:Int) → circuit f s (i-d) = circuit f s i ∧
        circuit f s i = field (block f) i) ∧
      (∀ i : Int, 13<i → circuit f s i=false) := by
  obtain ⟨a,d,lo,h,_,e⟩ := periodic (positive f)
  rw [block_length] at lo
  refine ⟨a,d,h,fun s => ⟨?_,right s _⟩⟩
  intro i hi
  rw [circuit,put,put,if_pos (by omega),if_pos (by omega)]
  exact ⟨e i hi,rfl⟩

theorem running (f : Map) (s : Pair) : Running f (circuit f s) s := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [circuit,put,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Running.ready (h : Running f x s) :
    Ready x s (block f++[]) (field (block f)) := by
  rw [List.append_nil]
  exact ⟨fun i hi => (h.1 _ hi).trans (fixed_point (positive f) _ hi),h.2⟩

theorem Running.step (h : Running f x s) : Running f (stage x 13) (f s) :=
  h.ready.ordinary_block

theorem Running.intervene (h : Running f x s) (t : Pair) :
    Running f (altered x t) (f t) := h.ready.altered t

theorem Running.each (h : Running f x s) (n : Nat) :
    Running f (atLetter x n) (cycle f s n) := by
  induction n with
  | zero => rw [atLetter,Nat.mul_zero,stage_zero,cycle];exact h
  | succ n ih => rw [atLetter,Nat.mul_succ,stage_add,cycle];exact ih.step

theorem Running.readout (h : Running f x s) (n : Nat) :
    observe x n = cycle f s n := by rw [←physical,reads (h.each n).2]

theorem orbit (f : Map) (s : Pair) (n : Nat) :
    observe (circuit f s) n = cycle f s n :=
  (running f s).readout n

theorem repeated (f : Map) (s t : Pair) (n k : Nat) :
    let x := atLetter (circuit f s) n
    let u := cycle f s n
    raw x = u ∧ raw (onward x t.2) = (t.2,u.1) ∧ raw (both x t) = t ∧
    altered x u = stage x 13 ∧
    observe (altered x t) k = cycle f (f t) k ∧
    Same (atLetter (altered x t) k) (field (block f)) 0 := by
  have h := (running f s).each n
  have d := h.ready.adaptive t
  have e := h.intervene t
  exact ⟨d.1,d.2.2.1,d.2.2.2.2.1,h.ready.unmodified,e.readout k,(e.each k).1⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Live
