import Rule30.Crossing.Sweep

/-!
At every sufficiently late launch one of just twelve starting positions
contains a valid register which encounters the altered mode, whatever
the delimiter's residue. It walks left for an unbounded number of turns
through the 1110 background. The command it eventually executes reads
a value produced earlier by a different instruction on this same orbit.
-/
namespace Rule30.PhaseReader
open MovingCounter

private theorem aligned_background (j : Int) (m : Nat) (i : Int) :
    front bg (phase j) (j+12*m+6+i) = bg i := by
  let u := ((6+i)%4).toNat
  let y := j+12*m+6+i-(u:Int)
  have hu : u < 4 := by unfold u; omega
  have hy : phase y = phase j := by unfold phase y u; omega
  have tab := template y u (by omega)
  rw [hy, show y+↑u=j+12*m+6+i by unfold y; omega] at tab
  rw [tab]
  unfold bg background
  split <;> try split
  all_goals simp <;> unfold u <;> omega

private theorem aligned_left (b : Bool) (j : Int) (m : Nat)
    (room : j + 12*m + 22 < 0) (i : Int) (hi : i ≤ 4) :
    atSite (front (seed b) (phase j)) (j+12*m+6) i = bg i := by
  rw [atSite,← aligned_background j m i]
  apply light_cone
  intro k _ upper
  have := phase_le j
  simp [seed, show k ≠ 0 by omega]

private theorem stationary (k : Nat) : iterate true (true,true) k = (true,true) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,ih]; rfl

private theorem from_parts {x : Row} (c : Bool)
    (cmd : Command x c) (reg : Register x true true) (i : Nat) (hi : i ≤ 10) :
    x (-6+i) = if i = 0 then c else decide (i%4 ≠ 1) := by
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 by omega with
      e|e|e|e|e|e|e|e|e|e|e <;> subst i
  · exact cmd.mode
  · exact cmd.at5
  · exact cmd.at4
  · exact cmd.at3
  · exact cmd.at2
  · exact cmd.at1
  · exact reg.low
  · exact reg.at1
  · exact reg.at2
  · exact reg.at3
  · exact reg.high

private theorem baseline (b : Bool) (j : Int) (m u : Nat)
    (room : j + 12*m + 22 < 0) :
    Pattern (front (seed b) (phase j + 4*u)) (j+12*m-6*u) true := by
  let x := atSite (front (seed b) (phase j)) (j+12*m+6)
  have eq (i : Int) (hi : i ≤ 4) : x i = bg i := aligned_left b j m room i hi
  have p : Prefix x true := by
    intro i hi
    rw [eq _ (by omega)]
    exact (normal outline i hi).symm.trans (outline _ hi)
  have reg : Register x true true := by
    constructor <;> rw [eq _ (by decide)] <;> rfl
  have h := orbit p reg u
  rw [stationary] at h
  intro i hi
  rw [combine]
  have z := from_parts true h.1.command h.2 i hi
  unfold frame x at z
  rw [shift] at z
  rw [← z]
  unfold front
  congr 1
  omega

/-- At launch m, the low cell of this candidate register is at
y = j + 12m + 6. Every turn decreases y by six, moving left by two
physical sites. Its final command sees the altered mode exactly. -/
theorem approach (b : Bool) (n m u : Nat)
    (room : 12*m+23 ≤ length n) (hu : u ≤ 2*m) :
    Pattern (front (seed b) (span n + phase (site n) + 4*u)) (site n+12*m-6*u)
      (!(b && decide (u=2*m))) := by
  have e := length_site n
  have h := baseline b (site n) m u (by omega)
  intro i hi
  rw [show span n + phase (site n) + 4*u = phase (site n) + 4*u + span n by omega,
      toggle b n _ (by omega), h _ hi]
  by_cases z : i = 0
  · subst i
    have t : site n+12*(m:Int)-6*u+↑(0:Nat)=site n ↔ u=2*m := by omega
    simp [t,show site n+12*(m:Int)-6*u=site n ↔ u=2*m by omega]
  · simp [z,show site n+12*(m:Int)-6*u+i ≠ site n by omega]

theorem arrive (b : Bool) (n m : Nat) (room : 12*m+23 ≤ length n) :
    Pattern (front (seed b) (span n + phase (site n) + 8*m)) (site n) (!b) := by
  have h := approach b n m (2*m) room (Nat.le_refl _)
  rw [show 4*(2*m)=8*m by omega,show site n+12*(m:Int)-6*↑(2*m)=site n by omega] at h
  simpa using h

theorem run_at_arrival (b : Bool) (n m : Nat) (room : 12*m+23 ≤ length n) :
    Register (atSite (front (seed b) (span n + phase (site n) + 8*m + 4)) (site n))
      (!b) true := by
  rw [combine]
  exact (arrive b n m room).execute

/-- Distance parameter of the farthest receiver certified for this ray. -/
def range (n : Nat) := (length n - 23) / 12

def lane (n : Nat) : Int := site n + 12*range n + 6

theorem room_range {n : Nat} (h : 23 ≤ length n) :
    12*range n+23 ≤ length n := by unfold range; omega

theorem lanes {n : Nat} (h : 23 ≤ length n) :
    -28 ≤ lane n ∧ lane n ≤ -17 := by
  have := length_site n
  unfold lane range
  omega

theorem long_walk (n m : Nat) (hn : 12*m+19 ≤ n) : m ≤ range n := by
  have := (length_bounds n).1
  unfold range
  omega

theorem no_overlap {n : Nat} (h : 23 ≤ length n) :
    span n + phase (site n) + 8*range n + 4 < span (n+1) := by
  have := (length_bounds n).2
  have := phase_le (site n)
  unfold range span
  rw [Nat.pow_succ]
  omega

/-- A mode output is read again by a receiver arriving 2m turns after
launch. Editing only the earlier low bit reverses the later command
and later low bit. The intermediate delay can be arbitrarily long. -/
theorem transfer (n m : Nat) (room : 12*m+23 ≤ length n) (hm : 0 < m) :
    let j := site n
    let out := front (seed true) (early n)
    let lag := 8*m-4
    out j = false ∧ Pattern (front out lag) j false ∧
      Pattern (front (edit out j true) lag) j true ∧
      Register (atSite (front out (lag+4)) j) false true ∧
      Register (atSite (front (edit out j true) (lag+4)) j) true true := by
  intro j out lag
  have low : out j = false := (early_read n (by omega)).2
  have h : Pattern (front out lag) j false := by
    unfold out early lag
    rw [← combine, show span n + phase (site n) + 4 + (8*m-4) =
      span n + phase (site n) + 8*m by omega]
    exact arrive true n m room
  have other := flip_changes h
  rw [low] at other
  exact ⟨low,h,other,by rw [combine]; exact h.execute, by rw [combine]; exact other.execute⟩

end Rule30.PhaseReader
