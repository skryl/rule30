import Rule30.TransitLinkFeedback

/-!
A timing convention for following a written bit to a higher gate.
Use the first launch of the higher gate after a fixed minimum delay
of three or four lower periods. The minimum depends on the level
and seed. It never depends on the live data. At the selected launch
the next source is literally the previous physical XOR answer.
All intervening launches also execute.
-/
namespace Rule30.Transit.Link

def minimum (b : Bool) : Nat := if b then 3 else 4
def route (b : Bool) (q : Nat) : Nat := (q+minimum b+1)/2
def elapsed (b d : Bool) : Nat := if d then (if b then 3 else 5) else 4
def prior (b d : Bool) (k : Nat) := 2*k-elapsed b d

variable {x : Row} {p i : Nat} {r : Nat → Int}

theorem route.first (b : Bool) (q : Nat) :
    q+minimum b≤2*route b q ∧ ∀ j, j<route b q → 2*j<q+minimum b := by
  unfold route
  exact ⟨by omega,fun _ _ => by omega⟩

theorem route.bounds (b : Bool) (q : Nat) :
    q+3≤2*route b q ∧ 2*route b q≤q+5 := by
  unfold route minimum
  split <;> omega

theorem route.duration (b : Bool) (q : Nat) :
    2*route b q=q+elapsed b (decide (q%2=1)) := by
  cases b <;> simp [route,minimum,elapsed] <;> split <;> omega

theorem prior.correct (b d : Bool) (k : Nat) (lo : 5≤k) :
    let q := prior b d k
    5≤q ∧ decide (q%2=1)=d ∧ route b q=k := by
  cases b <;> cases d <;> simp [prior,elapsed,route,minimum] <;> omega

theorem raise_source (x : Row) (p : Nat) (r : Nat → Int) (i q : Nat) :
    source x p r (i+1) q=target x p r i (2*q) := by
  rw [source,target,launch,launch,time.raise]

/-- At the new level's predetermined slot the raw control receives
the exact answer. This comparison does not assert an unchanging
value throughout the intervening slots. -/
theorem Level.pass (h : Level x p r i) (q : Nat) :
    source x p r (i+1) (route (bias x p r i) q)=result x p r i q := by
  rw [raise_source,route.duration,← h.phase]
  cases d : source x p r i q
  · rw [show elapsed (bias x p r i) false=4 by rfl,
      show q+4=q+2+2 by omega,h.toggle,h.toggle,h.cnot,d]
    simp
  cases b : bias x p r i
  · rw [show elapsed false true=5 by rfl,show q+5=q+1+2+2 by omega,
      h.toggle,h.toggle,h.handoff,b]
    simp
  rw [show elapsed true true=3 by rfl,show q+3=q+1+2 by omega,h.toggle,h.handoff,b]
  simp

theorem Level.schedule (h : Level x p r i) (q : Nat) :
    let n := route (bias x p r i) q
    time p i q < time p i q+delay x p r i ∧
    time p i q+delay x p r i < time p (i+1) n ∧
    time p (i+1) n ≤ time p i q+5*period p i := by
  have ⟨l,u⟩ := h.bounded
  obtain ⟨a,b⟩ := route.bounds (bias x p r i) q
  have f := Nat.mul_le_mul_left (period p i) a
  have g := Nat.mul_le_mul_left (period p i) b
  rw [Nat.mul_add,Nat.mul_comm _ 3] at f
  rw [Nat.mul_add,Nat.mul_comm _ 5] at g
  dsimp only
  rw [time.raise,time,time]
  omega

/-- The strict schedule with no waiting skips is also available.
It reads the written value with the stated phase-dependent sign. -/
theorem Level.immediate (h : Level x p r i) (q : Nat) :
    source x p r (i+1) (q/2+1)=
      (result x p r i q ^^ (if source x p r i q then bias x p r i else true)) := by
  rw [raise_source]
  rcases show q=2*(q/2) ∨ q=2*(q/2)+1 by omega with e|e
  · rw [show 2*(q/2+1)=q+2 by omega,h.toggle,h.cnot,h.phase,if_neg (by simp;omega)]
    simp [show q%2≠1 by omega]
  rw [show 2*(q/2+1)=q+1 by omega,h.handoff,h.phase,if_pos (by simp;omega)]

end Rule30.Transit.Link
