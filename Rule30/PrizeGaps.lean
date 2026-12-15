import Lean.Elab.Term
import Rule30.CenterAlternating

/-!
Alternating center columns force restrictions on the distances between
high responses at low ticks. Prefix masks include both possible exterior
bits on every step. Thus exclusions apply even with an arbitrary right tail.
-/

namespace Rule30.Center.Alt

open Masks Cycle Reverse

/-- Pull a target set back across one low/high pair of center ticks. -/
private def back (n a : Nat) := pre n false (pre n true a)

private def waitFor (n a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => back n (waitFor n a j)

/-- A mismatched observation rules out the word. A match must force
the continuation set at the next low tick. -/
private def readBit (n : Nat) (b : Bool) (a : Nat) :=
  mask n false (!b) ||| back n a

private def readZeros (n a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => readBit n false (readZeros n a j)

/-- Read a high sample and the d-1 subsequent lows, leaving the
terminal high sample for the next gap or the final check. -/
private def readGap (n d a : Nat) :=
  readBit n true (readZeros n a (d-1))

private def avoidTwo (n d e : Nat) :=
  readGap n d (readGap n e (mask n false false))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem avoid54 :
    waitFor 17 (avoidTwo 17 5 4) 29 = full 17 := by
  decide +kernel

variable {x : Row} {i z : Int} {T k j n d e a : Nat}

private def InSet (x : Row) (i : Int) (T k n a : Nat) :=
  Member (run x (T+2*k)) i n a

private theorem advance {s : Nat} {b : Bool}
    (h : Member (run x s) i n (pre n b a)) (bit : run x s i = b) :
    Member (run x (s+1)) i n a := by
  rw [← bit] at h
  exact pre_step _ _ _ _ h

private theorem Phase.move (ph : Phase x i T) (h : InSet x i T k n (back n a)) :
    InSet x i T (k+1) n a := by
  unfold InSet back at *
  rw [show T+2*(k+1) = T+2*k+1+1 by omega]
  exact advance (advance h (ph k).1) (ph k).2

private theorem Phase.wait (ph : Phase x i T) (h : InSet x i T k n (waitFor n a j)) :
    InSet x i T (k+j) n a := by
  induction j generalizing k with
  | zero => exact h
  | succ j ih =>
    rw [waitFor] at h
    rw [show k+(j+1) = k+1+j by omega]
    exact ih (ph.move h)

private theorem Phase.enter (ph : Phase x i T)
    (cert : waitFor n a j = full n) (late : j ≤ k) : InSet x i T k n a := by
  have first : InSet x i T (k-j) n (waitFor n a j) := by
    rw [cert,InSet,Member,full_bit,decide_eq_true (short _ _ _)]
  simpa only [Nat.sub_add_cancel late] using ph.wait first

private theorem Phase.sample {b : Bool} (ph : Phase x i T) (pos : 0 < n)
    (h : InSet x i T k n (mask n false b)) : q x i T k = b := by
  apply mask_ok pos (ph k).1
  rw [(ph k).1]
  exact h

private theorem Phase.read {b : Bool} (ph : Phase x i T) (pos : 0 < n)
    (h : InSet x i T k n (readBit n b a)) (bit : q x i T k = b) :
    InSet x i T (k+1) n a := by
  rw [InSet,Member,readBit,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with mismatch | step
  · have ne := ph.sample (k:=k) (b:=!b) pos mismatch
    rw [bit] at ne
    cases b <;> contradiction
  exact ph.move step

private theorem Phase.silence (ph : Phase x i T) (pos : 0 < n)
    (h : InSet x i T k n (readZeros n a j))
    (off : ∀ s, k ≤ s → s < k+j → q x i T s = false) :
    InSet x i T (k+j) n a := by
  induction j generalizing k with
  | zero => exact h
  | succ j ih =>
    rw [readZeros] at h
    rw [show k+(j+1) = k+1+j by omega]
    exact ih (ph.read pos h (off _ (by omega) (by omega)))
      (fun s l r => off s (by omega) (by omega))

private theorem Phase.cross (ph : Phase x i T) (pos : 0 < n)
    (h : InSet x i T k n (readGap n d a)) (g : Gap (q x i T) k d) :
    InSet x i T (k+d) n a := by
  rw [readGap] at h
  have hd := g.pos
  rw [show k+d = k+1+(d-1) by omega]
  exact ph.silence pos (ph.read pos h g.first)
    (fun s l r => g.zeros s (by omega) (by omega))

private theorem Phase.avoid (ph : Phase x i T) (pos : 0 < n)
    (h : InSet x i T k n (avoidTwo n d e))
    (g : Gap (q x i T) k d) (f : Gap (q x i T) (k+d) e) : False := by
  rw [avoidTwo] at h
  have off := ph.sample pos (ph.cross pos (ph.cross pos h g) f)
  rw [f.last] at off
  contradiction

/-- A five cannot be followed by a four from the 29th pair onward.
This uses the alternating input alone, with no hypothesis on an edge. -/
theorem Phase.no_five_four (ph : Phase x i T) (late : 29 ≤ k)
    (g : Gap (q x i T) k 5) (h : Gap (q x i T) (k+5) 4) : False :=
  ph.avoid (by decide : 0 < 17) (ph.enter avoid54 late) g h

/-- Arbitrarily late exits from five land on two or three. -/
theorem Phase.short_switches (ph : Phase x i T) (edge : Edge x z) (k : Nat)
    (late : 29 ≤ k) (near : z ≤ i+↑(2*k)) :
    ∃ u e, k ≤ u ∧ u ≤ 8*k + 5*(T+(i-z).toNat) + 125 ∧
      Gap (q x i T) u 5 ∧ Gap (q x i T) (u+5) e ∧ (e=2 ∨ e=3) := by
  obtain ⟨u,e,L,R,a,b,lo,hi⟩ := ph.switches edge k (by omega) near
  have ne : e ≠ 4 := by
    rintro rfl
    exact ph.no_five_four (by omega) a b
  exact ⟨u,e,L,R,a,b,by omega⟩

/-- At any late gap, check that a four can only be entered from a two
and only exited to a five. -/
private def localFour :=
  (avoidTwo 13 4 2 &&& avoidTwo 13 4 3) &&&
  (avoidTwo 13 4 4 &&& avoidTwo 13 5 4 &&& avoidTwo 13 3 4)

private def persist : Nat → Nat
  | 0 => localFour
  | j+1 => localFour &&& back 13 (persist j)

private def safe := persist 7

/- The first check proves closure under every exterior choice.
The next two establish entry one pair after the endpoint of a gap. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem safe_checks :
    safe = localFour &&& back 13 safe ∧
    waitFor 13 (readGap 13 5 (mask 13 false false ||| back 13 safe)) 14 = full 13 ∧
    waitFor 13 (readGap 13 3 (mask 13 false false ||| back 13 safe)) 1 = full 13 := by
  decide +kernel

private theorem Phase.safe_step (ph : Phase x i T) (h : InSet x i T k 13 safe) :
    InSet x i T k 13 localFour ∧ InSet x i T (k+1) 13 safe := by
  rw [safe_checks.1,InSet,Member,Nat.testBit_and,Bool.and_eq_true] at h
  exact ⟨h.1,ph.move h.2⟩

private theorem Phase.safe_later (ph : Phase x i T)
    (h : InSet x i T k 13 safe) (later : k ≤ j) : InSet x i T j 13 localFour := by
  have all (m : Nat) : InSet x i T (k+m) 13 safe := by
    induction m with
    | zero => exact h
    | succ m ih => exact (ph.safe_step ih).2
  have now := all (j-k)
  rw [Nat.add_sub_of_le later] at now
  exact (ph.safe_step now).1

private theorem Phase.safe_entry (ph : Phase x i T)
    (g : Gap (q x i T) k d)
    (enter : (d = 5 ∧ 14 ≤ k) ∨ (d = 3 ∧ 1 ≤ k)) :
    InSet x i T (k+d+1) 13 safe := by
  have h : InSet x i T k 13 (readGap 13 d (mask 13 false false ||| back 13 safe)) := by
    rcases enter with ⟨rfl,l⟩|⟨rfl,l⟩
    · exact ph.enter safe_checks.2.1 l
    · exact ph.enter safe_checks.2.2 l
  have step := ph.cross (by decide) h g
  rw [InSet,Member,Nat.testBit_or,Bool.or_eq_true] at step
  rcases step with off|ok
  · have low := ph.sample (k:=k+d) (b:=false) (by decide : 0 < 13) off
    rw [g.last] at low
    contradiction
  exact ph.move ok

/- A second, overlapping prefix eliminates the transient without an edge.
At sites i+11 and i+12 the potentially troublesome branch has a forced
24-tick trace. Ten more cells, measured from i+11, exclude that trace.
Every prediction below is conditional on missing the terminal set. -/
private abbrev Label := Bool × Bool
private def off : Label := (false,false)
private def rise : Label := (false,true)
private def on : Label := (true,false)

private def trace : List Label :=
  [off,on,on,on,rise,on,off,off,
   off,off,off,rise,rise,on,on,on,
   off,on,on,on,rise,on,off,off]

private def Follows (i : Int) : Row → List Label → Prop
  | _, [] => True
  | x, b::w =>
    x i = b.1 ∧ (b.1 = false → x (i+1) = b.2) ∧ Follows i (step x) w

private def reject : List Label → Nat
  | [] => 0
  | b::w =>
    pre 10 b.1 (reject w) ||| (if b.1 then 0 else mask 10 false (!b.2))

private theorem reject_ok {w : List Label} (h : Member x i 10 (reject w))
    (seen : Follows i x w) : False := by
  induction w generalizing x with
  | nil =>
    rw [Member,reject,Nat.zero_testBit] at h
    contradiction
  | cons b w ih =>
    rw [Follows] at seen
    rw [Member,reject,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with next|opp
    · rw [← seen.1] at next
      exact ih (pre_step _ _ _ _ next) seen.2.2
    cases hb : b.1 with
    | true =>
      rw [hb,if_pos rfl,Nat.zero_testBit] at opp
      contradiction
    | false =>
      have low := seen.1.trans hb
      have opposite : x (i+1) = !b.2 := by
        apply mask_ok (by decide : 0 < 10) low
        rw [low]
        simpa [hb,Member] using opp
      rw [seen.2.1 hb] at opposite
      cases eq : b.2 <;> simp [eq] at opposite

private def site (n j : Nat) (bit : Bool) :=
  if bit then full n ^^^ zeroes n j else zeroes n j

private def labelMask (b : Label) :=
  site 13 10 b.1 &&& (if b.1 then full 13 else site 13 11 b.2)

private theorem site_ok {b : Bool} (lt : j < n) (h : Member x i n (site n j b)) :
    x (i+1+j) = b := by
  cases b <;> simp [Member,site,Nat.testBit_xor,full_bit,short,
    zeroes_bit lt (short x (i+1) n),word_bit _ _ lt] at h <;> exact h

private theorem label_ok {b : Label} (h : Member x i 13 (labelMask b)) :
    x (i+11) = b.1 ∧ (b.1 = false → x (i+11+1) = b.2) := by
  rw [Member,labelMask,Nat.testBit_and,Bool.and_eq_true] at h
  have a := site_ok (x:=x) (i:=i) (b:=b.1) (by decide : 10 < 13) h.1
  rw [show i+1+↑(10:Nat) = i+11 by omega] at a
  refine ⟨a,fun low => ?_⟩
  have hi := h.2
  rw [low,if_neg (by decide)] at hi
  rw [show i+11+1 = i+1+↑(11:Nat) by omega]
  exact site_ok (by decide : 11 < 13) hi

private def Driven (i : Int) : Row → Bool → List Label → Prop
  | _, _, [] => True
  | x, c, _::w => x i = c ∧ Driven i (step x) (!c) w

private theorem Phase.driven (ph : Phase x i T) (k : Nat) (w : List Label) :
    Driven i (run x (T+2*k)) false w := by
  match w with
  | [] => trivial
  | [_] => exact ⟨(ph k).1,trivial⟩
  | _::_::w =>
    refine ⟨(ph k).1,(ph k).2,?_⟩
    change Driven i (run x (T+2*k+1+1)) false w
    rw [show T+2*k+1+1 = T+2*(k+1) by omega]
    exact ph.driven (k+1) w

/-- The first set guarantees a, the second guarantees a or the trace. -/
private def project (a : Nat) : Bool → List Label → Nat × Nat
  | _, [] => (a,full 13)
  | c, b::w =>
    let next := project a (!c) w
    let lower := pre 13 c next.1
    (lower, lower ||| (labelMask b &&& pre 13 c next.2))

private theorem project_ok {c : Bool} {w : List Label} (drive : Driven i x c w) :
    (Member x i 13 (project a c w).1 → Member (run x w.length) i 13 a) ∧
    (Member x i 13 (project a c w).2 →
      Member (run x w.length) i 13 a ∨ Follows (i+11) x w) := by
  induction w generalizing x c with
  | nil => exact ⟨fun h => h,fun _ => .inr trivial⟩
  | cons b w ih =>
    rw [Driven] at drive
    obtain ⟨lower,upper⟩ := ih drive.2
    rw [List.length_cons,Nat.add_comm w.length 1,run_add,project]
    have pass (m : Nat) (h : Member x i 13 (pre 13 c m)) :
        Member (step x) i 13 m := by
      rw [← drive.1] at h
      exact pre_step _ _ _ _ h
    refine ⟨fun h => lower (pass _ h),fun h => ?_⟩
    rw [Member,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|seen
    · exact .inl (lower (pass _ hit))
    rw [Nat.testBit_and,Bool.and_eq_true] at seen
    rcases upper (pass _ seen.2) with hit|tail
    · exact .inl hit
    obtain ⟨bit,reply⟩ := label_ok (x:=x) (i:=i) (b:=b) seen.1
    exact .inr ⟨bit,reply,tail⟩

private def bridge (d : Nat) := (project (waitFor 13 localFour d) false trace).2

private def cover :=
  bridge 23 ||| waitFor 13 (bridge 18 |||
    waitFor 13 (bridge 16 ||| waitFor 13 (bridge 12) 4) 2) 5

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem bridge_checks :
    reject trace = full 10 ∧ waitFor 13 cover 15 = full 13 := by
  decide +kernel

private theorem Phase.bridge_ok (ph : Phase x i T) (h : InSet x i T k 13 (bridge d)) :
    InSet x i T (k+12+d) 13 localFour := by
  rcases (project_ok (a:=waitFor 13 localFour d) (ph.driven k trace)).2 h with hit|seen
  · rw [← run_add,show trace.length = 24 by decide,show T+2*k+24 = T+2*(k+12) by omega] at hit
    exact ph.wait hit
  exact False.elim (reject_ok
    (by rw [bridge_checks.1,Member,full_bit,decide_eq_true (short _ _ _)]) seen)

private theorem Phase.reaches (ph : Phase x i T) (late : 50 ≤ k) :
    InSet x i T k 13 localFour := by
  have h := ph.enter (k:=k-35) bridge_checks.2 (by omega)
  rw [InSet,Member,cover,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with first|next
  · have hit := ph.bridge_ok (k:=k-35) (d:=23) first
    rwa [show k-35+12+23 = k by omega] at hit
  have h := ph.wait (k:=k-35) (j:=5) (n:=13)
    (a:=bridge 18 ||| waitFor 13 (bridge 16 ||| waitFor 13 (bridge 12) 4) 2) next
  rw [InSet,Member,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with second|next
  · have hit := ph.bridge_ok (k:=k-35+5) (d:=18) second
    rwa [show k-35+5+12+18=k by omega] at hit
  have h := ph.wait (k:=k-35+5) (j:=2) (n:=13)
    (a:=bridge 16 ||| waitFor 13 (bridge 12) 4) next
  rw [InSet,Member,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with third|last
  · have hit := ph.bridge_ok (k:=k-35+5+2) (d:=16) third
    rwa [show k-35+5+2+12+16=k by omega] at hit
  have hit := ph.bridge_ok (ph.wait (k:=k-35+5+2) (j:=4) (n:=13) (a:=bridge 12) last)
  rwa [show k-35+5+2+4+12+12=k by omega] at hit

private theorem Phase.at_four (ph : Phase x i T)
    (cert : InSet x i T k 13 localFour)
    (g : Gap (q x i T) k d) (h : Gap (q x i T) (k+d) e) :
    (d=4 → e=5) ∧ (e=4 → d=2) := by
  simp only [InSet,Member,localFour,Nat.testBit_and,Bool.and_eq_true] at cert
  rcases cert with ⟨⟨a42,a43⟩,⟨a44,a54⟩,a34⟩
  have gd := ph.bounds g
  have he := ph.bounds h
  constructor
  · rintro rfl
    rcases (show e=2 ∨ e=3 ∨ e=4 ∨ e=5 by omega) with rfl|rfl|rfl|rfl
    · exact False.elim (ph.avoid (by decide : 0 < 13) a42 g h)
    · exact False.elim (ph.avoid (by decide : 0 < 13) a43 g h)
    · exact False.elim (ph.avoid (by decide : 0 < 13) a44 g h)
    · rfl
  · rintro rfl
    rcases (show d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with rfl|rfl|rfl|rfl
    · rfl
    · exact False.elim (ph.avoid (by decide : 0 < 13) a34 g h)
    · exact False.elim (ph.avoid (by decide : 0 < 13) a44 g h)
    · exact False.elim (ph.avoid (by decide : 0 < 13) a54 g h)

/-- The two overlapping prefix checks force this relation after only
50 low/high pairs, for any input with or without an edge. -/
theorem Phase.stable_four (ph : Phase x i T) (late : 50 ≤ k)
    (g : Gap (q x i T) k d) (h : Gap (q x i T) (k+d) e) :
    (d=4 → e=5) ∧ (e=4 → d=2) :=
  ph.at_four (ph.reaches late) g h

/-- Once either entry condition is met, every later four must be between
a two and a five. Both implications concern adjacent, consecutive gaps. -/
theorem Phase.four_after (ph : Phase x i T) {s a : Nat}
    (w : Gap (q x i T) s a)
    (enter : (a = 5 ∧ 14 ≤ s) ∨ (a = 3 ∧ 1 ≤ s)) (late : s+a < k)
    (g : Gap (q x i T) k d) (h : Gap (q x i T) (k+d) e) :
    (d=4 → e=5) ∧ (e=4 → d=2) := by
  have cert := ph.safe_later (ph.safe_entry w enter) late
  exact ph.at_four cert g h

/-- The left edge supplies an explicit deadline for the four restriction.
For the single seed at the origin it starts at pair 122 + 2*T. -/
theorem Phase.four_neighbors (ph : Phase x i T) (edge : Edge x z)
    (late : 122 + 4*(z-i).toNat + 2*(T+(i-z).toNat) ≤ k)
    (g : Gap (q x i T) k d) (h : Gap (q x i T) (k+d) e) :
    (d=4 → e=5) ∧ (e=4 → d=2) := by
  obtain ⟨v,L,R,five⟩ := ph.fives edge (14+(z-i).toNat) (by omega) (by omega)
  exact ph.four_after five (.inl ⟨rfl,by omega⟩) (by omega) g h

/-- A mismatch at pair j forces an actual change of gap at least two
pairs earlier, because each hit is followed by a low response. -/
private theorem Phase.turn_before (ph : Phase x i T)
    (g : Gap (q x i T) k d) (lo : k ≤ j) (ne : q x i T (j+d) ≠ q x i T j) :
    ∃ v e, k ≤ v ∧ v+2 ≤ j ∧ Gap (q x i T) v d ∧
      Gap (q x i T) (v+d) e ∧ e ≠ d := by
  induction diff : j-k using Nat.strongRecOn generalizing k with
  | ind diff ih =>
    obtain ⟨e,h⟩ := ph.next g.last
    have gd := ph.bounds g
    have he := ph.bounds h
    have later : k+2 ≤ j := by
      by_cases eq : j=k
      · rw [eq,g.first,g.last] at ne
        exact False.elim (ne rfl)
      by_cases near : j=k+1
      · rw [g.zeros j (by omega) (by omega),h.zeros (j+d) (by omega) (by omega)] at ne
        exact False.elim (ne rfl)
      omega
    by_cases same : e=d
    · subst e
      have next : k+d ≤ j := by
        by_cases lt : j < k+d
        · rw [g.zeros j (by omega) lt,h.zeros (j+d) (by omega) (by omega)] at ne
          exact False.elim (ne rfl)
        omega
      obtain ⟨v,f,l,rest⟩ := ih (j-(k+d)) (by omega) h next rfl
      exact ⟨v,f,by omega,rest⟩
    exact ⟨k,e,Nat.le_refl _,later,g,h,same⟩

private theorem Phase.leave (ph : Phase x i T) (edge : Edge x z)
    (g : Gap (q x i T) k d) (near : z ≤ i+↑(2*k)) :
    ∃ v e, k ≤ v ∧ 2*v+4 ≤ T+4*k+2*d+(i-z).toNat ∧
      Gap (q x i T) v d ∧ Gap (q x i T) (v+d) e ∧ e ≠ d := by
  obtain ⟨j,L,R,bad⟩ := ph.breaks edge g.pos k (by have := g.pos; omega)
  obtain ⟨v,e,l,r,rest⟩ := ph.turn_before g L bad
  exact ⟨v,e,l,by omega,rest⟩

/-- A four goes directly to five. A two or three cannot change
without producing a five among the following two gaps. -/
theorem Phase.early_five (ph : Phase x i T) (edge : Edge x z) (k : Nat)
    (late : 50 ≤ k) (near : z ≤ i+↑(2*k)) :
    ∃ u, k ≤ u ∧ 2*u ≤ T+4*k+28+(i-z).toNat ∧ Gap (q x i T) u 5 := by
  obtain ⟨j,L,R,on⟩ := ph.often k
  obtain ⟨d,g⟩ := ph.next on
  have b := ph.bounds g
  by_cases five : d=5
  · subst d
    exact ⟨j,L,by omega,g⟩
  by_cases four : d=4
  · obtain ⟨e,h⟩ := ph.next g.last
    have eq := (ph.stable_four (by omega) g h).1 four
    subst e
    exact ⟨j+d,by omega,by omega,h⟩
  obtain ⟨v,e,l,r,a,h,ne⟩ := ph.leave edge g (by omega)
  have eb := ph.bounds h
  by_cases eq : e=5
  · subst e
    exact ⟨v+d,by omega,by omega,h⟩
  obtain ⟨f,p⟩ := ph.next h.last
  have same : f=5 := by
    by_cases yes : f=5
    · exact yes
    exact False.elim (ne (ph.sticky (by omega) a h p (by omega) eq yes).symm)
  subst f
  have entry := (ph.stable_four (by omega) a h).2
  exact ⟨v+d+e,by omega,by omega,p⟩

theorem Phase.early_switch (ph : Phase x i T) (edge : Edge x z) (k : Nat)
    (late : 50 ≤ k) (near : z ≤ i+↑(2*k)) :
    ∃ v e, k ≤ v ∧ 2*v ≤ 3*(T+(i-z).toNat)+8*k+62 ∧
      Gap (q x i T) v 5 ∧ Gap (q x i T) (v+5) e ∧ (e=2 ∨ e=3) := by
  obtain ⟨u,L,R,g⟩ := ph.early_five edge k late near
  obtain ⟨v,e,l,r,a,h,ne⟩ := ph.leave edge g (by omega)
  have b := ph.bounds h
  have entry := (ph.stable_four (by omega) a h).2
  exact ⟨v,e,by omega,by omega,a,h,by omega⟩

end Rule30.Center.Alt

namespace Rule30.Center
open Alt

/-- If the single-seed center acquires period two, its left neighbor
contains nine ones followed after a single zero by three or five ones.
The bounding zeros, including the shared one, are part of the conclusion. -/
theorem center_period_two_short_switch {T : Nat} (rep : Repeats Counter.one 0 T 2)
    (N : Nat) :
    ∃ t e, N ≤ t ∧ t ≤ 8*N + 11*T + 725 ∧ (e=4 ∨ e=6) ∧
      Gap (leftLow Counter.one 0) t 10 ∧ Gap (leftLow Counter.one 0) (t+10) e := by
  obtain ⟨s,lo,hi,ph⟩ := phase single rep
  obtain ⟨u,d,L,R,a,b,e⟩ := ph.short_switches single (max 29 (N/2+1)) (by omega) (by omega)
  have aa := ph.translate a
  have bb := ph.translate b
  rw [show s+2*(u+5) = s+2*u+10 by omega] at bb
  simp only [Int.sub_self,Int.toNat_zero,Nat.add_zero] at R
  exact ⟨s+2*u,2*d,by omega,by omega,by omega,aa,bb⟩

/-- Beyond T+100 the deadline for a switch is at most four times
the requested starting tick plus 66, independent of the transient. -/
theorem center_period_two_fast_switch {T : Nat} (rep : Repeats Counter.one 0 T 2)
    (N : Nat) :
    ∃ t e, N ≤ t ∧ t ≤ max (4*N+66) (4*T+466) ∧ (e=4 ∨ e=6) ∧
      Gap (leftLow Counter.one 0) t 10 ∧ Gap (leftLow Counter.one 0) (t+10) e := by
  obtain ⟨s,lo,hi,ph⟩ := phase single rep
  obtain ⟨u,d,L,R,a,b,e⟩ := ph.early_switch single (max 50 ((N+1-s)/2)) (by omega) (by omega)
  have aa := ph.translate a
  have bb := ph.translate b
  rw [show s+2*(u+5) = s+2*u+10 by omega] at bb
  simp only [Int.sub_self,Int.toNat_zero,Nat.add_zero] at R
  exact ⟨s+2*u,2*d,by omega,by omega,by omega,aa,bb⟩

end Rule30.Center

namespace Rule30.Center.Alt

open Masks Cycle Reverse

namespace Split

/-- Lift a mask on the nearest 13 sites to a mask on 21 sites. -/
private def liftMask (a : Nat) := repeatBlock (2^13) a 8

private def forbidFour := readGap 13 4 (mask 13 false false)
private def allowed := liftMask (avoidTwo 13 2 2 &&& forbidFour)
private def refine : Nat → Nat
  | 0 => allowed
  | n+1 => allowed &&& back 21 (refine n)

/- Only the inductive invariant needs 21 sites. Each local test uses
13 sites, with its membership bit repeated for every exterior prefix.
The iteration proposes a numeral and the three kernel checks verify
entry, closure and the restrictions separately. -/
elab "splitCandidate%" : term => do
  return Lean.mkRawNatLit (refine 54)

private def safe := splitCandidate%

section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

private theorem closed : safe &&& back 21 safe = safe := by decide +kernel

private theorem covered : safe &&& allowed = safe := by decide +kernel

private theorem entry : back 21 (safe ||| liftMask (avoidTwo 13 3 3)) = full 21 := by
  decide +kernel
end

variable {x : Row} {i : Int} {T k j a : Nat}

private theorem cropMore (x : Row) (i : Int) (m n : Nat) :
    word x i (m+n) % 2^m = word x i m := by
  induction n with
  | zero => exact Nat.mod_eq_of_lt (short _ _ _)
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2
      (show m ≤ m+n by omega)),crop,ih]

private theorem shrink (h : InSet x i T k 21 (liftMask a)) :
    InSet x i T k 13 a := by
  rw [InSet,Member,liftMask,repeat_bit,Bool.and_eq_true,
    show 21 = 13+8 by decide,cropMore] at h
  exact h.2

private theorem stay (ph : Phase x i T) (h : InSet x i T k 21 safe) (late : k ≤ j) :
    InSet x i T j 13 (avoidTwo 13 2 2 &&& forbidFour) := by
  have all (n : Nat) : InSet x i T (k+n) 21 safe := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have pair : InSet x i T (k+n) 21 (safe &&& back 21 safe) := by
        rw [closed]
        exact ih
      rw [InSet,Member,Nat.testBit_and,Bool.and_eq_true] at pair
      exact ph.move pair.2
  have pair : InSet x i T j 21 (safe &&& allowed) := by
    rw [covered,← Nat.add_sub_of_le late]
    exact all _
  rw [InSet,Member,Nat.testBit_and,Bool.and_eq_true] at pair
  exact shrink pair.2

end Split

open Split

variable {x : Row} {i : Int} {T k j : Nat}

/-- Two consecutive gaps of three starting after the initial response
exclude all subsequent fours and all pairs of twos. No edge is needed. -/
theorem Phase.after_double_three (ph : Phase x i T) (pos : 0 < k)
    (g : Gap (q x i T) k 3) (h : Gap (q x i T) (k+3) 3) (late : k ≤ j) :
    ¬Gap (q x i T) j 4 ∧ ¬(Gap (q x i T) j 2 ∧ Gap (q x i T) (j+2) 2) := by
  have start := ph.enter (n:=21) (j:=1) (k:=k)
    (a:=Split.safe ||| liftMask (avoidTwo 13 3 3)) entry pos
  rw [InSet,Member,Nat.testBit_or,Bool.or_eq_true] at start
  rcases start with yes|no
  · have cert := stay ph yes late
    rw [InSet,Member,Nat.testBit_and,Bool.and_eq_true] at cert
    constructor
    · intro four
      have off := ph.sample (by decide : 0 < 13)
        (ph.cross (by decide : 0 < 13) (a:=mask 13 false false) cert.2 four)
      rw [four.last] at off
      contradiction
    · exact fun p => ph.avoid (by decide : 0 < 13) cert.1 p.1 p.2
  · exact False.elim (ph.avoid (by decide : 0 < 13) (shrink no) g h)

/-- Some suffix either excludes each pair of threes, or excludes
both fours and pairs of twos. -/
theorem Phase.eventual_split (ph : Phase x i T) :
    ∃ N, (∀ k ≥ N, ¬(Gap (q x i T) k 3 ∧ Gap (q x i T) (k+3) 3)) ∨
      (∀ k ≥ N, ¬Gap (q x i T) k 4 ∧ ¬(Gap (q x i T) k 2 ∧ Gap (q x i T) (k+2) 2)) := by
  by_cases hit : ∃ k > 0, Gap (q x i T) k 3 ∧ Gap (q x i T) (k+3) 3
  · obtain ⟨k,pos,g,h⟩ := hit
    exact ⟨k,.inr (fun _ late => ph.after_double_three pos g h late)⟩
  exact ⟨1,.inl (fun k pos both => hit ⟨k,pos,both⟩)⟩

end Rule30.Center.Alt
