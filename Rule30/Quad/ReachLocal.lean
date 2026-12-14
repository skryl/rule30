import Rule30.Quad.ReachCone

/-!
At any location in any Rule 30 orbit, a zero opens a path from the
next location to every reading at least five ticks later. The path
contains genuine one-site comparisons on the unmodified orbit.
-/
namespace Rule30.Quad.Reach
namespace Cone
open Rule30.Plan.Packed

def fromTime (s t w : Nat) := test s t 1 ||| (test s t 0 &&& w)

/-- Last link from the right, or from the same site with an earlier path. -/
def paths : Nat → Nat
  | 0 => 0
  | 1 => fromTime 0 1 (paths 0)
  | 2 => fromTime 1 2 (paths 1) ||| fromTime 0 2 (paths 0)
  | t+3 => fromTime (t+2) (t+3) (paths (t+2)) |||
      fromTime (t+1) (t+3) (paths (t+1)) |||
      fromTime t (t+3) (paths t)

def origin := variableMask 7 15

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem ready :
    (fromTime 0 3 (ones lanes) ||| fromTime 1 3 (ones lanes) |||
     fromTime 2 3 (ones lanes)) = ones lanes := by decide +kernel

private theorem crosses : origin ||| (paths 5 &&& paths 6 &&& paths 7) = ones lanes :=
  by decide +kernel

variable {x : Row} {j : Int} {k s t : Nat}

theorem first (x : Row) (j : Int) :
    ∃ s<3, Link x s (j+1) 3 j ∨ Link x s j 3 j := by
  obtain ⟨k,lt,a⟩ := cover x j
  have branch (s : Nat) (past : s<3)
      (hit : (fromTime s 3 (ones lanes)).testBit k=true) :
      Link x s (j+1) 3 j ∨ Link x s j 3 j := by
    rw [fromTime,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hit
    rcases hit with h|h
    · exact Or.inl (active a lt past (by omega) (by decide) (by decide) h)
    right
    simpa only [Int.natCast_zero,Int.add_zero] using
      active a lt past (by omega) (by decide) (by decide) h.1
  have z := congrArg (fun v => Nat.testBit v k) ready
  simp only [Nat.testBit_or,Bool.or_eq_true,ones_bit,decide_eq_true lt] at z
  rcases z with (h|h)|h
  · exact ⟨0,by decide,branch 0 (by decide) h⟩
  · exact ⟨1,by decide,branch 1 (by decide) h⟩
  exact ⟨2,by decide,branch 2 (by decide) h⟩

theorem sound (a : Covers x j k 7 words) (lt : k<lanes)
    (short : t≤7) (hit : (paths t).testBit k=true) : Higher x 0 t j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have branch (s : Nat) (past : s<t) (len : t≤s+3)
        (e : (fromTime s t (paths s)).testBit k=true) : Higher x 0 t j := by
      rw [fromTime,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at e
      rcases e with h|⟨h,m⟩
      · exact ⟨s,Nat.zero_le _,(active a lt past len short (by decide) h).path⟩
      have prev := ih s past (by omega) m
      apply prev.continuePath
      simpa only [Int.natCast_zero,Int.add_zero] using active a lt past len short (by decide) h
    cases t with
    | zero => simp [paths] at hit
    | succ t =>
      cases t with
      | zero =>
        rw [paths] at hit
        exact branch _ (by omega) (by omega) hit
      | succ t =>
        cases t with
        | zero =>
          rw [paths,Nat.testBit_or,Bool.or_eq_true] at hit
          rcases hit with e|e
          · exact branch _ (by omega) (by omega) e
          exact branch _ (by omega) (by omega) e
        | succ t =>
          rw [paths,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at hit
          rcases hit with (e|e)|e
          · exact branch _ (by omega) (by omega) e
          · exact branch _ (by omega) (by omega) e
          exact branch _ (by omega) (by omega) e

theorem cross (low : x j=false) (early : 5≤t) (late : t≤7) : Higher x 0 t j := by
  obtain ⟨k,lt,a⟩ := cover x j
  have off : origin.testBit k=false := by
    have z := a.center
    rw [words,strip_bit _ lt (show 7<15 by decide)] at z
    exact z.trans low
  have z := congrArg (fun v => Nat.testBit v k) crosses
  simp only [Nat.testBit_or,off,Bool.false_or,Nat.testBit_and,
    ones_bit,decide_eq_true lt,Bool.and_eq_true] at z
  apply sound a lt late
  rcases show t=5 ∨ t=6 ∨ t=7 by omega with rfl|rfl|rfl
  · exact z.1.1
  · exact z.1.2
  exact z.2

end Cone

variable {x : Row} {j : Int} {s t : Nat}

theorem from_zero (low : x j=false) (late : 5≤t) : Higher x 0 t j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t≤7
    · exact Cone.cross low late e
    obtain ⟨r,before,u|u⟩ := Cone.first (run x (t-3)) j
    · have q := u.delay
      rw [Nat.sub_add_cancel (by omega)] at q
      exact ⟨_,Nat.zero_le _,q.path⟩
    have q := u.delay
    rw [Nat.sub_add_cancel (by omega)] at q
    exact (ih (t-3+r) (by omega) (by omega)).continuePath q

theorem cross (low : run x s j=false) (late : s+5≤t) : Higher x s t j := by
  have h := (from_zero low (show 5≤t-s by omega)).delay
  rwa [Nat.add_zero,Nat.add_sub_of_le (by omega)] at h

end Rule30.Quad.Reach
