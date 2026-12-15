import Rule30.CompassBellHalfPath

/-!
A record cursor carries only its finite scan state. History describes
which state it reached at each position. The race sees only the lit
bit and coincidences of cursor positions. Its front cursor visits the
positions in order, through the dark observation. There the terminal
scan state and the rendezvous test give the verdict.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open Queue.Half (target Spot Device Line report)
open Crest (stream)

inductive History (x : Row) : Spot → State → Prop
  | first {z s} : Hop x 0 start z s → History x z s
  | more {z v s f} : History x z s → z.lit=true → Hop x z.time s v f → History x v f

def device (x : Row) : Device where
  start z := ∃ s, Hop x 0 start z s
  step z v := ∃ s f, History x z s ∧ z.lit=true ∧ Hop x z.time s v f

def alarm (x : Row) :=
  ∃ z s, History x z s ∧ z.lit=false ∧ result s (report (device x))

namespace Trail
variable {x : Row} {s f : State} {n i j : Nat} {z : Spot} (h : Trail x 0 start n f)

theorem visited (a : i≤n) : History x (h.point i) (h.state i) := by
  induction i with
  | zero => exact .first h.begin
  | succ i ih => exact .more (ih (by omega)) ((h.light _ (by omega)).mpr a) (h.hop _ a)

theorem inside (a : History x z s) : ∃ i, i≤n ∧ z=h.point i ∧ s=h.state i := by
  induction a with
  | first g => exact ⟨0,Nat.zero_le _,g.unique h.begin⟩
  | more _ b g ih =>
    obtain ⟨i,hi,rfl,rfl⟩ := ih
    have l := (h.light _ hi).mp b
    exact ⟨i+1,l,g.unique (h.hop i l)⟩

theorem later (a : i<j) (b : j≤n) : (h.point i).time<(h.point j).time := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := (h.hop j (by omega)).forward
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with e|e
    · rw [e];exact t
    exact Nat.lt_trans (ih e (by omega)) t

theorem known (a : i≤n) (g : History x (h.point i) s) : s=h.state i := by
  obtain ⟨j,b,eq,u⟩ := h.inside g
  have e := congrArg Spot.time eq
  rcases Nat.lt_trichotomy i j with v|v|v
  · exact False.elim (Nat.ne_of_lt (h.later v b) e)
  · rw [v];exact u
  exact False.elim (Nat.ne_of_lt (h.later v a) e.symm)

def line : Line (device x) n where
  pos := h.point
  origin z := by
    constructor
    · rintro ⟨s,g⟩
      exact (g.unique h.begin).1
    rintro rfl
    exact ⟨_,h.begin⟩
  light := h.light
  hop i a z := by
    constructor
    · rintro ⟨s,f,g,_,b⟩
      rw [h.known (Nat.le_of_lt a) g] at b
      exact (b.unique (h.hop i a)).1
    rintro rfl
    exact ⟨_,_,h.visited (by omega),(h.light _ (by omega)).mpr a,h.hop i a⟩
  later _ a := (h.hop _ a).forward

include h in
theorem finalOnly (g : History x z s) (d : z.lit=false) : s=f := by
  obtain ⟨i,a,rfl,rfl⟩ := h.inside g
  have no : ¬i<n := by rw [←h.light i a,d];simp
  rw [show i=n by omega,h.final]

include h in
theorem exact : alarm x ↔ result f (interior n) := by
  have e : report (device x)=interior n := propext h.line.correct
  constructor
  · rintro ⟨z,s,g,d,a⟩
    rwa [h.finalOnly g d,e] at a
  intro a
  exact ⟨_,_,h.visited (Nat.le_refl _),
    Bool.eq_false_iff.mpr (fun g => Nat.lt_irrefl _ ((h.light _ (Nat.le_refl _)).mp g)),
    by rw [h.final,e];exact a⟩

end Trail

theorem anyPayload (z : Nat) (w : Bits) :
    alarm ((code target z).row w) ↔ Halts CTS.next target.marked (CTS.initial target.prog w) := by
  obtain ⟨h⟩ := board (stream target z w) start rfl
  exact h.exact.trans (allInputs w).symm

theorem detects (w : Bits) :
    alarm (input target w) ↔ Halts CTS.next target.marked (CTS.initial target.prog w) :=
  anyPayload (program target) w

/-- The verdict includes arbitrarily late marked launches after
the first input pass. It need not coincide in time with one. -/
theorem measured (w : Bits) :
    alarm (input target w) ↔
      ∃ i, atTime (input target w) (clock (radius target w) (input target w) i)=true :=
  (detects w).trans (Bell.detects target w)

theorem strict : ¬Ring.Peak.Color.regular (fun w => alarm (input target w)) :=
  Queue.Half.nonregular (fun _ => detects _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
