import Rule30.MovingReelSparkPort

/-!
Two highs before exhaustion are necessary and sufficient. All high
probes are identical local contacts. Delay may be arbitrary before
the first one, between the two, or after the last one on a quiet run.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open Rotor.Front.Pair.Compass.Queue.Flare (first lit)
open Cancel.Feedback
open Cascade (Ready Stamp Low Spaced gap layout)

variable {z : Row} {s n i t : Nat} {u v : Word} {a b r : Bool}

theorem Port.endQuiet (h : Port z s n [] a) : ¬detector.eventually z := by
  rintro ⟨t,f⟩
  rw [fires] at f
  by_cases l : t<s
  · exact h.dark _ l f
  cases a
  · have q := h.openField
    rw [slots,layout] at q
    rw [←Nat.add_sub_of_le (show s≤t by omega),run_add,q,←run_add] at f
    exact (Cascade.background _).quiet (by decide) (by unfold Cancel.color;omega) f
  have e : Ready 0 s [] (run z s) := h.ready
  have p := (e.verdict True.intro).mp ⟨t-s,by
    rw [←run_add,Nat.add_sub_of_le (by omega),fires];exact f⟩
  simp at p

theorem Port.verdict (h : Port z s n u a) :
    detector.eventually z ↔ 2≤a.toNat+u.count true := by
  induction u generalizing a n s with
  | nil => exact iff_of_false h.endQuiet (by cases a <;> decide)
  | cons b u ih =>
    rw [List.count_cons]
    cases b
    · simpa using ih h.skip
    cases a
    · rw [ih h.write]
      simp [Bool.toNat] <;> try omega
      rw [←List.count_pos_iff];omega
    exact iff_of_true ⟨_,(fires _).mpr h.exit.1⟩ (by simp [Bool.toNat] <;> omega)

theorem correct (u : Word) :
    detector.eventually (seed u) ↔ ForwardLoom.Bobbin.Fifo.Depth.stops (input u) := by
  rw [(start _).verdict,outcome];simp

theorem Port.reach (count : a.toNat+u.count true=r.toNat) (h : Port z s n (u++v) a) :
    ∃t,Port z t (n+u.length) v r := by
  induction u generalizing n s a with
  | nil =>
    have e : a=r := by cases a <;> cases r <;> simp at count ⊢
    subst a;exact ⟨s,h⟩
  | cons b u ih =>
    rw [List.count_cons] at count
    rw [List.cons_append] at h
    rw [List.length_cons,show n+(u.length+1)=n+1+u.length by omega]
    cases b
    · exact ih (by simpa using count) h.skip
    cases a
    · exact ih (by simp [Bool.toNat] at count ⊢;omega) h.write
    cases r <;> simp [Bool.toNat] at count <;> omega

theorem reached (h : u.count true=a.toNat) (v : Word) :
    ∃s,Port (seed (u++v)) s u.length v a := by
  have f := (start (u++v)).reach (u:=u) (v:=v) (r:=a) (by simpa using h)
  rwa [Nat.zero_add] at f

theorem hit (h : u.count true=1) (v : Word) :
    first (seed (u++true::v)) (477+143*u.length) := by
  obtain ⟨_,e⟩ := reached (a:=true) h (true::v)
  exact e.exit

theorem quiet (h : u.count true≤1) : ¬detector.eventually (seed u) := by
  rw [correct,outcome];omega

theorem trailing (u : Word) (n k : Nat) :
    slots n (u++List.replicate k false)=slots n u := by
  induction u generalizing n with
  | nil =>
    simp only [List.nil_append,slots]
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,slots,ih]
  | cons b u ih => cases b <;> simp [slots,ih]

theorem unchanged (u : Word) (k : Nat) : seed (u++List.replicate k false)=seed u := by
  rw [seed,seed,trailing]

theorem bounded (l : s+45≤clock n) (u : Word) :
    s+Cascade.span 0 s (slots n u)≤clock (n+u.length) := by
  induction u generalizing s n with
  | nil => rw [slots,Cascade.span,List.length_nil,Nat.add_zero,Nat.add_zero];omega
  | cons b u ih =>
    rw [List.length_cons,show n+(u.length+1)=n+1+u.length by omega]
    cases b
    · rw [slots];exact ih (by rw [(dates n).1] at l;rw [(dates (n+1)).1];omega)
    rw [slots,Cascade.span,←Nat.add_assoc,Cascade.gap_end (Nat.le_trans (Nat.le_add_right _ _) l)]
    exact ih (more n)

theorem exterior (u : Word) (j : Int) :
    (j<6-32*↑(clock u.length) ∨ -40<j) → seed u j=ether j := by
  have r := (start u).room
  have g := spaced r u
  rintro (l|l)
  · have f := bounded r u
    simp only [Nat.zero_add] at f
    rw [seed,Cascade.exterior g j (by omega),ether]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [seed,Cascade.clear_seam g l];rfl

end Rule30.MovingReel.Spark
