import Rule30.ForwardPaceWindow

/-!
Stage changes determine all durations. A non-stop hit doubles the
duration at the first tap and quadruples it at the second. Between
hits, the duration stays fixed. The depth of the next hit is never
calculated by the reader.
-/
namespace Rule30.ForwardPace
open ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel code data)
open Pulse (Word)
open CTS (Program)

def width (r : Device) : Stage → Nat
  | .waiting c => r.P*2^(c.head+2)
  | .half c _ _ => r.P*2^(c.head+3)
  | .stopped => 1

def query (r : Device) (f : Source) (m : Option Nat) (s : Stage) (k b : Nat) :=
  pulse r (window f b (width r s)) m k s

def schedule (r : Device) (s : Stage) (b : Nat) :=
  ((requests r s).map (date b (width r s))).mergeSort (fun i j => decide (i≤j))

theorem upper (r : Device) (s : Stage) (b : Nat) :
    (schedule r s b).length≤3 ∧ (schedule r s b).Pairwise (· ≤ ·) := by
  have a := List.sorted_mergeSort (le:=fun i j : Nat => decide (i≤j))
    (by intro i j k; simp;omega) (by intro i j; simp;omega)
    ((requests r s).map (date b (width r s)))
  simp only [schedule,List.length_mergeSort,List.length_map,three,true_and]
  simpa using a

theorem sufficient {r : Device} {s : Stage} {f g : Source} {k b : Nat} (m : Option Nat)
    (h : ∀ t∈schedule r s b, f k t=g k t) : query r f m s k b=query r g m s k b := by
  apply localPulse
  intro t e
  exact h _ (by rw [schedule,List.mem_mergeSort];exact List.mem_map.mpr ⟨t,e,rfl⟩)

theorem positive (r : Device) (s : Stage) : 0<width r s := by
  have h : 0<r.P := by
    unfold Device.P Queue.budget Tally.period HeadBoundary.power
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) (by decide)
  cases s
  · exact Nat.mul_pos h (Nat.two_pow_pos _)
  · exact Nat.mul_pos h (Nat.two_pow_pos _)
  exact Nat.lt_succ_self _

theorem slot {r : Device} {s : Stage} {b t : Nat} (h : t∈schedule r s b) :
    b≤t ∧ t<b+width r s := by
  rw [schedule,List.mem_mergeSort] at h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact inside _ _ _ (positive r s)

theorem pause (a : Int) (k b : Nat) (r : Device) (s : Stage) :
    let t := b+width r s
    a-↑(k+1:Nat)+↑t=a-↑k+↑(t-1:Nat) := by
  have := positive r s
  dsimp only
  omega

variable {p : Program} {w : Word} {f : Source} {s : Stage} {k : Nat}

theorem record (g : genuine p w f) (v : valid p s k) (m : Option Nat) (b : Nat) :
    query (device p) f m s k b=pulse (device p) f m k s := by
  cases s with
  | stopped => rfl
  | waiting c =>
    apply localPulse
    intro t _
    rw [width,ForwardSlice.period]
    exact congrFun (measured g (h:=c.head+1) v b) t
  | half c x y =>
    apply localPulse
    intro t _
    rw [width,ForwardSlice.period]
    exact congrFun (measured g (h:=c.head+2) v b) t

theorem preserved (g : genuine p w f) (v : valid p s k) (m : Option Nat) :
    valid p (pulse (device p) f m k s).1 (k+1) := by
  cases s with
  | stopped => trivial
  | waiting c =>
    change k≤depth p (c.head+1) at v
    rcases Nat.eq_or_lt_of_le v with rfl|u
    · simp only [pulse,ForwardSlice.period,g.hit,if_true,valid]
      exact farther p (by omega)
    simp only [pulse,ForwardSlice.period,g.before _ _ _ u,Bool.false_eq_true,if_false,valid]
    exact u
  | half c a b =>
    change k≤depth p (c.head+2) at v
    rcases Nat.eq_or_lt_of_le v with rfl|u
    · simp only [pulse,ForwardSlice.period,g.hit,if_true,complete,resume]
      split
      · trivial
      rename_i e
      simp only [valid,(Control.shift _ _ _ 0).2.1,future]
      exact farther p (by omega)
    simp only [pulse,ForwardSlice.period,g.before _ _ _ u,Bool.false_eq_true,if_false,valid]
    exact u

end Rule30.ForwardPace
