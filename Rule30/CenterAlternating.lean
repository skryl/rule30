import Rule30.CenterCycle

/-!
A necessary condition specific to an alternating column. Inspect its
right neighbor only at the low ticks. A high response corresponds
exactly to a zero of the left neighbor. Such events have highly
constrained distances but cannot become periodic.
-/

namespace Rule30.Center.Alt
open Masks Cycle Reverse

def Phase (x : Row) (i : Int) (T : Nat) :=
  ∀ k : Nat, run x (T+2*k) i = false ∧ run x (T+2*k+1) i = true

def q (x : Row) (i : Int) (T k : Nat) := run x (T+2*k) (i+1)

private def pair (v : Nat) := pre 7 false (pre 7 true v)

private def avoid : List Bool → Nat
  | [] => 0
  | b::w => pair (avoid w) ||| mask 7 false (!b)

private def zeros : Nat → List Bool
  | 0 => []
  | n+1 => false :: zeros n

private def gaps : List Nat → List Bool
  | [] => [true]
  | d::w => true :: (zeros (d-1) ++ gaps w)

private theorem checks :
    avoid (zeros 5) = full 7 ∧ avoid (gaps [1]) = full 7 ∧
    pair (avoid (gaps [2,3])) = full 7 ∧ pair (avoid (gaps [3,2])) = full 7 ∧
    pair (avoid (gaps [3,4])) = full 7 ∧ pair (avoid (gaps [2,4,2])) = full 7 ∧
    pair (avoid (gaps [2,4,3])) = full 7 ∧ pair (avoid (gaps [2,4,4])) = full 7 :=
  by decide +kernel

variable {x : Row} {i : Int} {T k j m n d e f a b : Nat}

private def At (x : Row) (i : Int) (T k a : Nat) :=
  Member (run x (T+2*k)) i 7 a

private theorem pass {s : Nat} {c : Bool}
    (h : Member (run x s) i 7 (pre 7 c a)) (bit : run x s i = c) :
    Member (run x (s+1)) i 7 a := by
  rw [← bit] at h
  exact pre_step _ _ _ _ h

private theorem Phase.advance (ph : Phase x i T) (h : At x i T k (pair a)) :
    At x i T (k+1) a := by
  unfold At pair at *
  rw [show T+2*(k+1)=T+2*k+1+1 by omega]
  exact pass (pass h (ph k).1) (ph k).2

private theorem start : At x i T k (full 7) := by
  rw [At,Member,full_bit,decide_eq_true (short _ _ _)]

private def Read (r : Nat → Bool) : Nat → List Bool → Prop
  | _, [] => True
  | s, b::bs => r s = b ∧ Read r (s+1) bs

private theorem Phase.exclude {w : List Bool} (ph : Phase x i T)
    (h : At x i T k (avoid w)) (trace : Read (q x i T) k w) : False := by
  induction w generalizing k with
  | nil =>
    rw [avoid,At,Member,Nat.zero_testBit] at h
    contradiction
  | cons c cs ih =>
    rw [avoid,At,Member,Nat.testBit_or,Bool.or_eq_true] at h
    rw [Read] at trace
    rcases h with step | bit
    · apply ih (ph.advance step) trace.2
    · have opp : run x (T+2*k) (i+1) = !c := by
        apply mask_ok (by decide : 0 < 7) (ph k).1
        rw [(ph k).1]
        exact bit
      rw [q,opp] at trace
      cases c <;> simp at trace

private theorem Phase.later {w : List Bool} (ph : Phase x i T)
    (cert : pair (avoid w) = full 7) (pos : 0 < k)
    (trace : Read (q x i T) k w) : False := by
  have ready : At x i T (k-1) (pair (avoid w)) := by rw [cert]; exact start
  have v := ph.advance ready
  rw [Nat.sub_add_cancel pos] at v
  exact ph.exclude v trace

structure Gap (r : Nat → Bool) (k d : Nat) : Prop where
  pos : 0 < d
  first : r k = true
  last : r (k+d) = true
  zeros : ∀ j, k < j → j < k+d → r j = false

private theorem zeroRead {r : Nat → Bool} {w : List Bool}
    (off : ∀ j, k ≤ j → j < k+n → r j = false)
    (last : Read r (k+n) w) : Read r k (zeros n ++ w) := by
  induction n generalizing k with
  | zero => exact last
  | succ n ih =>
    rw [zeros,List.cons_append,Read]
    refine ⟨off _ (by omega) (by omega),ih (fun j lo hi => off _ (by omega) (by omega)) ?_⟩
    rwa [show k+1+n=k+(n+1) by omega]

private theorem Gap.finish {r : Nat → Bool} (g : Gap r k d) :
    Read r k (gaps [d]) := by
  rw [gaps,Read,gaps]
  refine ⟨g.first,zeroRead (fun j lo hi => g.zeros j (by omega) (by have := g.pos; omega)) ?_⟩
  rw [show k+1+(d-1)=k+d by have := g.pos;omega,Read]
  exact ⟨g.last,trivial⟩

private theorem Gap.join {r : Nat → Bool} {ds : List Nat} (g : Gap r k d)
    (next : Read r (k+d) (gaps ds)) :
    Read r k (gaps (d::ds)) := by
  rw [gaps,Read]
  refine ⟨g.first,zeroRead (fun j lo hi => g.zeros j (by omega) (by have := g.pos;omega)) ?_⟩
  rwa [show k+1+(d-1)=k+d by have := g.pos;omega]

private theorem first_on {r : Nat → Bool} (hit : r j = true) (lo : k ≤ j) :
    ∃ a, k ≤ a ∧ a ≤ j ∧ r a = true ∧ ∀ s, k ≤ s → s < a → r s = false := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ s, k ≤ s ∧ s < j ∧ r s = true
    · obtain ⟨s,left,right,on⟩ := earlier
      obtain ⟨a,la,ra,rest⟩ := ih s right on left
      exact ⟨a,la,by omega,rest⟩
    refine ⟨j,lo,by omega,hit,?_⟩
    intro s left right
    cases eq : r s with
    | false => rfl
    | true => exact False.elim (earlier ⟨s,left,right,eq⟩)

/-- The right neighbor is high at one or more of any five successive low ticks. -/
theorem Phase.often (ph : Phase x i T) (k : Nat) :
    ∃ j, k ≤ j ∧ j < k+5 ∧ q x i T j = true := by
  apply Classical.byContradiction
  intro none
  apply ph.exclude (w:=zeros 5) (k:=k) (by rw [checks.1]; exact start)
  have h : Read (q x i T) k (zeros 5 ++ []) := by
    refine zeroRead ?_ ?_
    · intro j lo hi
      cases b : q x i T j with
      | false => rfl
      | true => exact False.elim (none ⟨j,lo,hi,b⟩)
    · trivial
  rwa [List.append_nil] at h

theorem Phase.next (ph : Phase x i T) (hit : q x i T k = true) :
    ∃ d, Gap (q x i T) k d := by
  obtain ⟨j,lo,_,on⟩ := ph.often (k+1)
  obtain ⟨a,left,right,atA,off⟩ := first_on on lo
  exact ⟨a-k,by omega,hit,by rwa [Nat.add_sub_of_le (by omega : k ≤ a)],
    fun s l r => off _ (by omega) (by omega)⟩

/-- Consecutive responses are between two and five cycles apart. -/
theorem Phase.bounds (ph : Phase x i T) (gap : Gap (q x i T) k d) :
    2 ≤ d ∧ d ≤ 5 := by
  have pos := gap.pos
  by_cases short : d=1
  · subst d
    exact False.elim (ph.exclude (by rw [checks.2.1]; exact start) gap.finish)
  obtain ⟨j,lo,hi,on⟩ := ph.often (k+1)
  by_cases long : 5 < d
  · rw [gap.zeros _ (by omega) (by omega)] at on
    contradiction
  omega

/-- In a gap sequence without a five, a two or a three cannot
change until one of the following two gaps is a five. -/
theorem Phase.sticky (ph : Phase x i T) (late : 0 < k)
    (g : Gap (q x i T) k d) (h : Gap (q x i T) (k+d) e)
    (j : Gap (q x i T) (k+d+e) f)
    (small : d ≤ 3) (nextShort : e ≠ 5) (afterShort : f ≠ 5) : d = e := by
  have gd := ph.bounds g
  have he := ph.bounds h
  have jf := ph.bounds j
  have two := g.join h.finish
  have three := g.join (h.join j.finish)
  rcases checks with ⟨_,_,a,b,c,p,u,v⟩
  by_cases same : d = e
  · exact same
  apply False.elim
  rcases (show d=2 ∧ e=3 ∨ d=3 ∧ e=2 ∨ d=3 ∧ e=4 ∨ d=2 ∧ e=4 by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ph.later a late two
  · exact ph.later b late two
  · exact ph.later c late two
  rcases (show f=2 ∨ f=3 ∨ f=4 by omega) with rfl|rfl|rfl
  · exact ph.later p late three
  · exact ph.later u late three
  · exact ph.later v late three

private theorem Phase.repeats (ph : Phase x i T) (d : Nat) :
    Repeats x i T (2*d) := by
  intro t ht
  let j := (t-T)/2
  rcases (show t=T+2*j ∨ t=T+2*j+1 by unfold j;omega) with eq|eq
  · rw [eq,show T+2*j+2*d = T+2*(j+d) by omega,(ph (j+d)).1,(ph j).1]
  · rw [eq,show T+2*j+1+2*d = T+2*(j+d)+1 by omega,(ph (j+d)).2,(ph j).2]

variable {z : Int}

/-- At a low tick, the left neighbor is exactly the complement of
the response. At a high tick the left neighbor is always high. -/
theorem Phase.left (ph : Phase x i T) (k : Nat) :
    run x (T+2*k) (i-1) = !q x i T k ∧ run x (T+2*k+1) (i-1) = true := by
  have first := (ph k).2
  rw [run,step,localRule,(ph k).1] at first
  have second := (ph (k+1)).1
  rw [show T+2*(k+1)=T+2*k+1+1 by omega,run,step,localRule,(ph k).2] at second
  constructor
  · unfold q
    cases h : run x (T+2*k) (i+1) <;> simpa [h] using first
  · simpa using second

/-- The response cannot repeat, with an explicit deadline for a
failure of any proposed period. -/
theorem Phase.breaks (ph : Phase x i T) (edge : Edge x z)
    (pos : 0 < d) (k : Nat) (near : z < i+↑(T+2*k+2*d)) :
    ∃ j, k ≤ j ∧ 2*j ≤ T+4*k+2*d+(i-z).toNat ∧ q x i T (j+d) ≠ q x i T j := by
  obtain ⟨t,lo,hi,bad⟩ := conflict edge (by omega : 0 < 2*d) (ph.repeats d)
    (T+2*k) (by omega) (by omega)
  obtain ⟨low,ne⟩ := leak (ph.repeats d) (by omega) bad
  let j := (t-T)/2
  have eq : t=T+2*j := by
    by_cases v : t=T+2*j+1
    · rw [v,(ph j).2] at low
      contradiction
    unfold j
    omega
  refine ⟨j,by omega,by omega,?_⟩
  rw [eq,show T+2*j+2*d=T+2*(j+d) by omega] at ne
  exact ne

theorem Phase.aperiodic (ph : Phase x i T) (edge : Edge x z)
    (pos : 0 < d) (k : Nat) : ∃ j ≥ k, q x i T (j+d) ≠ q x i T j := by
  obtain ⟨j,lo,_,ne⟩ := ph.breaks edge pos (k+(z-i).toNat) (by omega)
  exact ⟨j,by omega,ne⟩

private theorem Phase.turn (ph : Phase x i T)
    (gap : Gap (q x i T) k d) (lo : k ≤ j) (ne : q x i T (j+d) ≠ q x i T j) :
    ∃ u e, k ≤ u ∧ u ≤ j ∧ Gap (q x i T) u d ∧ Gap (q x i T) (u+d) e ∧ e ≠ d := by
  induction diff : j-k using Nat.strongRecOn generalizing k with
  | ind diff ih =>
    obtain ⟨e,next⟩ := ph.next gap.last
    by_cases same : e=d
    · subst e
      have pos := gap.pos
      by_cases eq : k=j
      · rw [← eq,gap.first,gap.last] at ne
        exact False.elim (ne rfl)
      have later : k+d ≤ j := by
        by_cases lt : j < k+d
        · rw [gap.zeros j (by omega) lt,next.zeros (j+d) (by omega) (by omega)] at ne
          exact False.elim (ne rfl)
        omega
      obtain ⟨u,e,l,r,rest⟩ := ih (j-(k+d)) (by omega) next later rfl
      exact ⟨u,e,by omega,r,rest⟩
    exact ⟨k,e,Nat.le_refl _,lo,gap,next,same⟩

private theorem Phase.shift (ph : Phase x i T) (edge : Edge x z)
    (gap : Gap (q x i T) k d) (near : z ≤ i+↑(2*k)) :
    ∃ u e, k ≤ u ∧ 2*u ≤ T+4*k+10+(i-z).toNat ∧ Gap (q x i T) u d ∧
      Gap (q x i T) (u+d) e ∧ e ≠ d := by
  have b := ph.bounds gap
  obtain ⟨j,l,r,bad⟩ := ph.breaks edge gap.pos k (by omega)
  obtain ⟨u,e,lo,hi,g,h,ne⟩ := ph.turn gap l bad
  exact ⟨u,e,lo,by omega,g,h,ne⟩

private theorem Phase.soon (ph : Phase x i T) (edge : Edge x z)
    (gap : Gap (q x i T) k d) (near : z ≤ i+↑(2*k)) (late : 0 < k)
    (small : d ≤ 3) :
    ∃ u, k ≤ u ∧ 2*u ≤ T+4*k+30+(i-z).toNat ∧ Gap (q x i T) u 5 := by
  obtain ⟨u,e,lo,hi,g,h,ne⟩ := ph.shift edge gap near
  by_cases eq : e=5
  · subst e
    exact ⟨u+d,by omega,by omega,h⟩
  obtain ⟨f,v⟩ := ph.next h.last
  by_cases fs : f=5
  · subst f
    have b := ph.bounds h
    exact ⟨u+d+e,by omega,by omega,v⟩
  exact False.elim (ne (ph.sticky (by omega) g h v small eq fs).symm)

/-- Arbitrarily late gaps of five cycles are mandatory. The lower and
upper bounds here are measured from the beginning of the alternating
phase, in units of two ticks. -/
theorem Phase.fives (ph : Phase x i T) (edge : Edge x z)
    (k : Nat) (late : 0 < k) (near : z ≤ i+↑(2*k)) :
    ∃ u, k ≤ u ∧ u ≤ 4*k + 2*(T+(i-z).toNat) + 60 ∧ Gap (q x i T) u 5 := by
  obtain ⟨j,lo,hi,on⟩ := ph.often k
  obtain ⟨d,gap⟩ := ph.next on
  have b := ph.bounds gap
  by_cases long : d=5
  · subst d; exact ⟨j,lo,by omega,gap⟩
  by_cases four : d=4
  · subst d
    obtain ⟨u,e,l,r,_,h,ne⟩ := ph.shift edge gap (by omega)
    have eBounds := ph.bounds h
    by_cases eq : e=5
    · subst e; exact ⟨u+4,by omega,by omega,h⟩
    obtain ⟨v,L,R,yes⟩ := ph.soon edge h (by omega) (by omega) (by omega)
    exact ⟨v,by omega,by omega,yes⟩
  obtain ⟨v,L,R,yes⟩ := ph.soon edge gap (by omega) (by omega) (by omega)
  exact ⟨v,by omega,by omega,yes⟩

/-- Gaps of five cycles followed by a shorter gap recur indefinitely. -/
theorem Phase.switches (ph : Phase x i T) (edge : Edge x z)
    (k : Nat) (late : 0 < k) (near : z ≤ i+↑(2*k)) :
    ∃ u e, k ≤ u ∧ u ≤ 8*k + 5*(T+(i-z).toNat) + 125 ∧
      Gap (q x i T) u 5 ∧ Gap (q x i T) (u+5) e ∧ 2 ≤ e ∧ e ≤ 4 := by
  obtain ⟨u,lo,hi,gap⟩ := ph.fives edge k late near
  obtain ⟨v,e,l,r,h,g,ne⟩ := ph.shift edge gap (by omega)
  have b := ph.bounds g
  exact ⟨v,e,by omega,by omega,h,g,by omega,by omega⟩

/-- Phase alignment for a period-two hypothesis, using the fact that
a leftmost initial black cell precludes a constant tail. -/
theorem phase (edge : Edge x z) (rep : Repeats x i T 2) :
    ∃ s, T ≤ s ∧ s ≤ T+1 ∧ Phase x i s := by
  obtain ⟨u,d,late,pos,_,off,on,_⟩ := short_runs edge (by decide) rep T
  have high : run x (u+1) i = true := on 0 (by omega)
  let s := T+(u-T)%2
  let n := (u-T)/2
  have lo : T ≤ s := by unfold s;omega
  have eq : s+2*n=u := by unfold s n;omega
  have multi (j : Nat) (hj : T ≤ j) (k : Nat) :
      run x (j+2*k) i = run x j i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show j+2*(k+1)=j+2*k+2 by omega,rep _ (by omega),ih]
  refine ⟨s,lo,by unfold s;omega,?_⟩
  intro k
  rw [multi _ lo,show s+2*k+1=s+1+2*k by omega,multi (s+1) (by omega),
      ← multi s lo n,← multi (s+1) (by omega) n,eq,
      show s+1+2*n=u+1 by omega,off,high]
  exact ⟨rfl,rfl⟩

def leftLow (x : Row) (i : Int) (t : Nat) : Bool := !run x t (i-1)

theorem Phase.translate (ph : Phase x i T) (g : Gap (q x i T) k d) :
    Gap (leftLow x i) (T+2*k) (2*d) := by
  have even (j : Nat) : leftLow x i (T+2*j) = q x i T j := by
    rw [leftLow,(ph.left j).1,Bool.not_not]
  refine ⟨by have := g.pos;omega,by rw [even,g.first],
    by rw [show T+2*k+2*d=T+2*(k+d) by omega,even,g.last],?_⟩
  intro t lo hi
  let j := (t-T)/2
  rcases (show t=T+2*j ∨ t=T+2*j+1 by unfold j;omega) with e|e
  · rw [e,even,g.zeros j (by omega) (by omega)]
  · rw [e,leftLow,(ph.left j).2]
    rfl

end Rule30.Center.Alt

namespace Rule30.Center
open Alt

/-- If a period of two were possible for the center, its immediate
left neighbor would have arbitrarily late runs of nine ones followed
after one zero by a run of three, five or seven ones. The four endpoints
exhibited by the two gap statements include one shared endpoint. -/
theorem center_period_two_neighbors {T : Nat} (rep : Repeats Counter.one 0 T 2) (N : Nat) :
    ∃ t e, N ≤ t ∧ t ≤ 8*N + 11*T + 277 ∧ (e=4 ∨ e=6 ∨ e=8) ∧
      Gap (leftLow Counter.one 0) t 10 ∧ Gap (leftLow Counter.one 0) (t+10) e := by
  obtain ⟨s,lo,hi,ph⟩ := phase single rep
  obtain ⟨u,d,L,R,a,b,dl,dr⟩ := ph.switches single (N/2+1) (by omega) (by omega)
  have aa := ph.translate a
  have bb := ph.translate b
  rw [show s+2*(u+5)=s+2*u+10 by omega] at bb
  simp only [Int.sub_self,Int.toNat_zero,Nat.add_zero] at R
  exact ⟨s+2*u,2*d,by omega,by omega,by omega,aa,bb⟩

end Rule30.Center
