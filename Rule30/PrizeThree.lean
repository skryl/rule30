import Lean.Elab.Term
import Rule30.CenterAlternating

/-!
An irreversible restriction on responses to an alternating column.
A train of seven fives, or the shorter trigger 5,3,5,3,5, puts an
18-cell prefix into a forward-invariant set. The set excludes two and
four permanently and constrains how the remaining threes are separated.
This is conditional on alternation. It does not exclude alternation.
-/

namespace Rule30.Center.Alt

open Masks Cycle Reverse

/-- Consecutive distances between high samples. The empty list
still requires the terminal high sample. -/
def Train (r : Nat → Bool) : Nat → List Nat → Prop
  | k, [] => r k = true
  | k, d::ds => Gap r k d ∧ Train r (k+d) ds

/-- Beyond this point only 3 and 5 are possible. Two threes must have
one or at least three fives between them, and the short separation
cannot occur three times in succession. -/
def Locked (r : Nat → Bool) (k : Nat) :=
  ∀ j ≥ k, (∀ d, Gap r j d → d=3 ∨ d=5) ∧
    ¬Train r j [3,3] ∧ ¬Train r j [3,5,5,3] ∧ ¬Train r j [3,5,3,5,3,5,3]

namespace Lock

private def back (a : Nat) := pre 18 false (pre 18 true a)

private def read (b : Bool) (a : Nat) := mask 18 false (!b) ||| back a

private def zeroRun (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => read false (zeroRun a n)

/-- Either the samples fail to match or the terminal prefix is in a. -/
private def scan (a : Nat) : List Nat → Nat
  | [] => mask 18 false false ||| a
  | d::ds => read true (zeroRun (scan a ds) (d-1))

private def allowed :=
  (scan 0 [2] &&& scan 0 [4]) &&&
  (scan 0 [3,3] &&& scan 0 [3,5,5,3] &&& scan 0 [3,5,3,5,3,5,3])

private def refineSet : Nat → Nat
  | 0 => allowed
  | j+1 => allowed &&& back (refineSet j)

/- As in the repository's compass and relay proofs, use a computed
numeral only as a proposal. The kernel independently checks closure,
every local restriction, and entry. Splitting these checks keeps the
peak memory below that of verifying a single large conjunction. -/
elab "lockCandidate%" : term => do
  return Lean.mkRawNatLit (refineSet 23)

private def safe := lockCandidate%

section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

private theorem closed : safe &&& back safe = safe := by decide +kernel

private theorem singles :
    safe &&& scan 0 [2] = safe ∧ safe &&& scan 0 [4] = safe := by decide +kernel

private theorem doubled : safe &&& scan 0 [3,3] = safe := by decide +kernel

private theorem second : safe &&& scan 0 [3,5,5,3] = safe := by decide +kernel

private theorem third : safe &&& scan 0 [3,5,3,5,3,5,3] = safe := by decide +kernel

private theorem seven : scan safe [5,5,5,5,5,5,5] = full 18 := by decide +kernel

private theorem mixed : scan safe [5,3,5,3,5] = full 18 := by decide +kernel
end

variable {x : Row} {i : Int} {T k j d a : Nat}

private def At (x : Row) (i : Int) (T k a : Nat) :=
  Member (run x (T+2*k)) i 18 a

private theorem pass {t : Nat} {c : Bool}
    (h : Member (run x t) i 18 (pre 18 c a)) (bit : run x t i = c) :
    Member (run x (t+1)) i 18 a := by
  rw [← bit] at h
  exact pre_step _ _ _ _ h

private theorem move (ph : Phase x i T) (h : At x i T k (back a)) : At x i T (k+1) a := by
  unfold At back at *
  rw [show T+2*(k+1)=T+2*k+1+1 by omega]
  exact pass (pass h (ph k).1) (ph k).2

private theorem match_bit {b : Bool} (ph : Phase x i T)
    (h : At x i T k (mask 18 false b)) : q x i T k = b := by
  apply mask_ok (by decide : 0 < 18) (ph k).1
  rw [(ph k).1]
  exact h

private theorem advance {b : Bool} (ph : Phase x i T)
    (h : At x i T k (read b a)) (bit : q x i T k = b) : At x i T (k+1) a := by
  rw [At,Member,read,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with bad|ok
  · have opposite := match_bit (k:=k) (b:=!b) ph bad
    rw [bit] at opposite
    cases b <;> contradiction
  exact move ph ok

private theorem quiet (ph : Phase x i T) (h : At x i T k (zeroRun a d))
    (low : ∀ j, k ≤ j → j < k+d → q x i T j = false) : At x i T (k+d) a := by
  induction d generalizing k with
  | zero => exact h
  | succ d ih =>
    rw [zeroRun] at h
    rw [show k+(d+1)=k+1+d by omega]
    exact ih (advance ph h (low _ (by omega) (by omega)))
      (fun j l r => low j (by omega) (by omega))

private theorem follow {ds : List Nat} (ph : Phase x i T) (h : At x i T k (scan a ds))
    (path : Train (q x i T) k ds) : At x i T (k+ds.sum) a := by
  induction ds generalizing k with
  | nil =>
    rw [At,Member,scan,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with off|ok
    · have low := match_bit (k:=k) (b:=false) ph off
      rw [Train,low] at path
      contradiction
    exact ok
  | cons d ds ih =>
    rw [Train] at path
    obtain ⟨g,rest⟩ := path
    rw [scan] at h
    rw [List.sum_cons,← Nat.add_assoc]
    apply ih _ rest
    have pos := g.pos
    rw [show k+d=k+1+(d-1) by omega]
    exact quiet ph (advance ph h g.first) (fun j l r => g.zeros j (by omega) (by omega))

private theorem subset (h : At x i T k safe) (incl : safe &&& a = safe) :
    At x i T k a := by
  have both : At x i T k (safe &&& a) := by rw [incl]; exact h
  rw [At,Member,Nat.testBit_and,Bool.and_eq_true] at both
  exact both.2

private theorem excluded {ds : List Nat} (ph : Phase x i T) (h : At x i T k safe)
    (incl : safe &&& scan 0 ds = safe) : ¬Train (q x i T) k ds := by
  intro path
  have bad := follow ph (subset h incl) path
  rw [At,Member,Nat.zero_testBit] at bad
  contradiction

private theorem stable (ph : Phase x i T) (start : At x i T k safe) :
    Locked (q x i T) k := by
  have all (m : Nat) : At x i T (k+m) safe := by
    induction m with
    | zero => exact start
    | succ m ih => exact move ph (subset ih closed)
  intro j late
  have h := all (j-(k))
  rw [Nat.add_sub_of_le late] at h
  refine ⟨?_,excluded ph h doubled,excluded ph h second,excluded ph h third⟩
  intro d g
  have bounds := ph.bounds g
  have two : d ≠ 2 := by
    rintro rfl
    exact excluded ph h singles.1 ⟨g,g.last⟩
  have four : d ≠ 4 := by
    rintro rfl
    exact excluded ph h singles.2 ⟨g,g.last⟩
  omega

private theorem enter {ds : List Nat} (ph : Phase x i T)
    (test : scan safe ds = full 18) (path : Train (q x i T) k ds) :
    Locked (q x i T) (k+ds.sum) := by
  have start : At x i T k (scan safe ds) := by
    rw [test,At,Member,full_bit,decide_eq_true (short _ _ _)]
  exact stable ph (follow ph start path)

end Lock

variable {x : Row} {i z : Int} {T k j : Nat}

/-- Seven consecutive fives make any future two or four impossible. -/
theorem Phase.lock_seven (ph : Phase x i T)
    (g : Train (q x i T) k [5,5,5,5,5,5,5]) : Locked (q x i T) (k+35) :=
  Lock.enter ph Lock.seven g

/-- This shorter mixed sequence enters the same invariant. -/
theorem Phase.lock_mixed (ph : Phase x i T)
    (g : Train (q x i T) k [5,3,5,3,5]) : Locked (q x i T) (k+21) :=
  Lock.enter ph Lock.mixed g

/-- A particular four-three excursion cannot recur arbitrarily late.
Its middle five gaps force entry before the last gap even starts. -/
theorem Phase.no_return (ph : Phase x i T)
    (g : Train (q x i T) k [3,5,3,5,3,5,3]) (late : k+24 ≤ j) :
    ¬Train (q x i T) j [3,5,3,5,3,5,3] := by
  simp only [Train] at g
  obtain ⟨_,a,b,c,d,e,f,_⟩ := g
  have lock := ph.lock_mixed (k:=k+3) ⟨a,b,c,d,e,f.first⟩
  exact (lock j late).2.2.2

theorem Phase.eventually_excludes (ph : Phase x i T) :
    ∃ N, ∀ k ≥ N, ¬Train (q x i T) k [3,5,3,5,3,5,3] := by
  by_cases hit : ∃ k, Train (q x i T) k [3,5,3,5,3,5,3]
  · obtain ⟨k,g⟩ := hit
    exact ⟨k+24,fun _ late => ph.no_return g late⟩
  exact ⟨0,fun j _ g => hit ⟨j,g⟩⟩

/-- On a row with a left edge, entering this invariant forces
arbitrarily late threes immediately after fives. -/
theorem Phase.locked_threes (ph : Phase x i T) (edge : Edge x z)
    (state : Locked (q x i T) k) (N : Nat) :
    ∃ u, N ≤ u ∧ Gap (q x i T) u 5 ∧ Gap (q x i T) (u+5) 3 := by
  obtain ⟨u,e,L,_,g,h,_,hi⟩ := ph.switches edge (N+k+(z-i).toNat+1) (by omega) (by omega)
  have eq : e=3 := by
    have := (state (u+5) (by omega)).1 _ h
    omega
  subst e
  exact ⟨u,by omega,g,h⟩

private theorem Phase.even_low (ph : Phase x i T) (u : Nat) :
    leftLow x i (T+2*u) = q x i T u := by
  rw [leftLow,(ph.left u).1,Bool.not_not]

private theorem Phase.left_index (ph : Phase x i T) {t : Nat} (late : T ≤ t)
    (hit : leftLow x i t = true) : ∃ u, t = T+2*u := by
  let u := (t-T)/2
  by_cases odd : t=T+2*u+1
  · rw [odd,leftLow,(ph.left u).2] at hit
    contradiction
  exact ⟨u,by unfold u at *;omega⟩

private theorem Phase.decode {d : Nat} (ph : Phase x i T)
    (g : Gap (leftLow x i) (T+2*k) (2*d)) : Gap (q x i T) k d := by
  refine ⟨by have := g.pos;omega,?_,?_,?_⟩
  · rw [← ph.even_low]
    exact g.first
  · rw [← ph.even_low,show T+2*(k+d)=T+2*k+2*d by omega]
    exact g.last
  intro u lo hi
  rw [← ph.even_low]
  exact g.zeros _ (by omega) (by omega)

private theorem Phase.decode_train (ph : Phase x i T) (ds : List Nat)
    (path : Train (leftLow x i) (T+2*k) (ds.map (2*·))) : Train (q x i T) k ds := by
  induction ds generalizing k with
  | nil =>
    rw [List.map_nil,Train,ph.even_low] at path
    exact path
  | cons d ds ih =>
    rw [List.map_cons,Train] at path
    refine ⟨ph.decode path.1,ih ?_⟩
    rw [show T+2*(k+d)=T+2*k+2*d by omega]
    exact path.2

end Rule30.Center.Alt

namespace Rule30.Center
open Alt

/-- Under eventual period two, the left neighbor cannot contain
arbitrarily late runs of 5,9,5,9,5,9,5 ones separated and bounded
by single zeros. Distances are measured from zero to zero. -/
theorem center_period_two_no_return {T : Nat} (rep : Repeats Counter.one 0 T 2) :
    ∃ N, ∀ t ≥ N, ¬Train (leftLow Counter.one 0) t [6,10,6,10,6,10,6] := by
  obtain ⟨s,_,_,ph⟩ := phase single rep
  obtain ⟨K,excl⟩ := ph.eventually_excludes
  refine ⟨s+2*K,?_⟩
  intro t late train
  obtain ⟨u,rfl⟩ := ph.left_index (t:=t) (by omega) train.1.first
  exact excl u (by omega) (ph.decode_train (k:=u) [3,5,3,5,3,5,3] train)

/-- If seven runs of nine ones occur in succession on the left, every
subsequent zero-to-zero gap there has length six or ten. Arbitrarily
late gaps of ten followed immediately by six are then mandatory. -/
theorem center_period_two_seven {T t : Nat} (rep : Repeats Counter.one 0 T 2)
    (late : T < t)
    (train : Train (leftLow Counter.one 0) t [10,10,10,10,10,10,10]) :
    (∀ j ≥ t+70, ∀ d, Gap (leftLow Counter.one 0) j d → d=6 ∨ d=10) ∧
    (∀ N, ∃ u ≥ N, Gap (leftLow Counter.one 0) u 10 ∧
      Gap (leftLow Counter.one 0) (u+10) 6) := by
  obtain ⟨s,_,hi,ph⟩ := phase single rep
  obtain ⟨k,rfl⟩ := ph.left_index (t:=t) (by omega) train.1.first
  have lock := ph.lock_seven (ph.decode_train (k:=k) [5,5,5,5,5,5,5] train)
  constructor
  · intro j hj d g
    obtain ⟨u,rfl⟩ := ph.left_index (by omega) g.first
    obtain ⟨v,eq⟩ := ph.left_index (by omega) g.last
    have doubled : d=2*(v-u) := by omega
    rw [doubled] at g
    have allowed := (lock u (by omega)).1 _ (ph.decode g)
    omega
  intro N
  obtain ⟨u,lo,a,b⟩ := ph.locked_threes single lock N
  have left := ph.translate b
  rw [show s+2*(u+5)=s+2*u+10 by omega] at left
  exact ⟨s+2*u,by omega,ph.translate a,left⟩

end Rule30.Center

namespace Rule30.Center.Alt.Lock
open Masks Cycle Reverse

/- A long run of threes has an irreversible exit. Work with two
overlapping prefixes instead of a single 23-cell mask. If the 18-cell
model could miss the safe set at this exit, it would force a particular
trace at sites +10,+11. The 13-cell model based at +10 rejects it.

Each event is one low/high pair, with its required near response and two
predicted far samples. At the far boundary, 'lo' and 'hi' are low with
a specified right neighbor, 'on' is high and 'any' is unconstrained. -/

private abbrev Label := Option (Bool × Bool)
private abbrev Event := Bool × Label × Label

private def any : Label := none
private def lo : Label := some (false,false)
private def hi : Label := some (false,true)
private def on : Label := some (true,false)

private def first : List Event :=
  [(true,any,any),(false,any,any),(false,on,lo),(true,lo,hi),
   (false,hi,hi),(false,on,lo),(true,lo,hi),(false,hi,hi),
   (false,on,lo),(true,hi,on)]

private def rest : List Event :=
  [(false,lo,on),(false,on,on),(true,on,lo),(false,hi,on),
   (false,on,hi),(true,on,on),(false,lo,on),(false,on,hi),
   (true,on,on),(false,hi,hi),(false,on,on),(true,on,lo),
   (false,on,on),(false,on,on),(true,lo,on),(false,lo,lo),
   (false,lo,hi),(false,any,any),(false,any,any)]

private def labels : List Event → List Label
  | [] => []
  | (_,u,v)::w => u::v::labels w

private def requested : List Event → List Bool
  | [] => []
  | (b,_,_)::w => b::requested w

private def saw (x : Row) (i : Int) : Label → Prop
  | none => True
  | some (c,r) => x i = c ∧ (c=false → x (i+1) = r)

private def Trace (i : Int) : Row → List Label → Prop
  | _, [] => True
  | x, b::w => saw x i b ∧ Trace i (step x) w

private def reject : List Label → Nat
  | [] => 0
  | none::w => pre 13 false (reject w) &&& pre 13 true (reject w)
  | some (c,r)::w =>
    pre 13 c (reject w) ||| (if c then 0 else mask 13 false (!r))

private def site (n j : Nat) (b : Bool) :=
  if b then full n ^^^ zeroes n j else zeroes n j

private def mark : Label → Nat
  | none => full 18
  | some (c,r) => site 18 9 c &&& (if c then full 18 else site 18 10 r)

/-- The smaller set guarantees the target. The larger one guarantees
the target or the far trace, provided the near responses match. -/
private def survey (target : Nat × Nat) : List Event → Nat × Nat
  | [] => target
  | (b,u,v)::w =>
    let a := survey target w
    let low := read b a.1
    let high := pre 18 true a.1 ||| (mark v &&& pre 18 true a.2)
    (low, low ||| (mark u &&& pre 18 false high))

private def finish := (mask 18 false false ||| safe,full 18)
private def delay (a : Nat) : Nat → Nat
  | 0 => a
  | d+1 => back (delay a d)

elab "lockSurvey%" : term => do
  let pair := survey finish rest
  return Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero])
    (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
    (Lean.mkRawNatLit pair.1) (Lean.mkRawNatLit pair.2)

private def middle : Nat × Nat := lockSurvey%

section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000

private theorem last_checked : survey finish rest = middle := by decide +kernel

private theorem first_checked :
    delay (survey middle first).2 15 = full 18 := by decide +kernel

private theorem impossible : reject (labels (first ++ rest)) = full 13 := by decide +kernel

private theorem ends_three :
    back (scan 0 [3,2]) = full 18 ∧ back (scan 0 [3,4]) = full 18 := by
  decide +kernel
end

variable {x : Row} {i : Int} {T k j a d n : Nat}

private theorem reject_ok {w : List Label} (h : Member x i 13 (reject w))
    (seen : Trace i x w) : False := by
  induction w generalizing x with
  | nil =>
    rw [Member,reject,Nat.zero_testBit] at h
    contradiction
  | cons b w ih =>
    rw [Trace] at seen
    cases b with
    | none =>
      rw [Member,reject,Nat.testBit_and,Bool.and_eq_true] at h
      apply ih _ seen.2
      apply pre_step
      cases x i
      · exact h.1
      exact h.2
    | some b =>
      obtain ⟨c,r⟩ := b
      have obs := seen.1
      rw [saw] at obs
      rw [Member,reject,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with next|opp
      · rw [← obs.1] at next
        exact ih (pre_step _ _ _ _ next) seen.2
      cases c with
      | true =>
        rw [if_pos rfl,Nat.zero_testBit] at opp
        contradiction
      | false =>
        have opposite : x (i+1) = !r := by
          apply mask_ok (by decide : 0 < 13) obs.1
          rw [obs.1,Member]
          rw [if_neg (by decide : ¬false = true)] at opp
          exact opp
        rw [obs.2 rfl] at opposite
        cases r <;> contradiction

private theorem site_ok {b : Bool} (lt : j < n) (h : Member x i n (site n j b)) :
    x (i+1+j) = b := by
  cases b <;> simp [Member,site,Nat.testBit_xor,full_bit,short,
    zeroes_bit lt (short x (i+1) n),word_bit _ _ lt] at h <;> exact h

private theorem mark_ok {l : Label} (h : Member x i 18 (mark l)) : saw x (i+10) l := by
  cases l with
  | none => trivial
  | some b =>
    obtain ⟨c,r⟩ := b
    rw [Member,mark,Nat.testBit_and,Bool.and_eq_true] at h
    have initial := site_ok (x:=x) (i:=i) (b:=c) (by decide : 9 < 18) h.1
    rw [show i+1+↑(9:Nat) = i+10 by omega] at initial
    refine ⟨initial,fun low => ?_⟩
    have right := h.2
    rw [low,if_neg (by decide)] at right
    rw [show i+10+1 = i+1+↑(10:Nat) by omega]
    exact site_ok (by decide : 10 < 18) right

private def Samples (r : Nat → Bool) : Nat → List Bool → Prop
  | k, [] => r k = true
  | k, b::w => r k = b ∧ Samples r (k+1) w

private def bits : List Nat → List Bool
  | [] => []
  | d::ds => true :: (List.replicate (d-1) false ++ bits ds)

private theorem low_run {r : Nat → Bool} {w : List Bool}
    (off : ∀ j, k ≤ j → j < k+n → r j = false)
    (last : Samples r (k+n) w) : Samples r k (List.replicate n false ++ w) := by
  induction n generalizing k with
  | zero => exact last
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Samples]
    refine ⟨off _ (by omega) (by omega),ih (fun j l u => off j (by omega) (by omega)) ?_⟩
    rwa [show k+1+n=k+(n+1) by omega]

private theorem samples {r : Nat → Bool} {ds : List Nat} (h : Train r k ds) :
    Samples r k (bits ds) := by
  induction ds generalizing k with
  | nil => exact h
  | cons d ds ih =>
    rw [Train] at h
    have pos := h.1.pos
    rw [bits,Samples]
    refine ⟨h.1.first,low_run (fun j l u => h.1.zeros j (by omega) (by omega)) ?_⟩
    rw [show k+1+(d-1)=k+d by omega]
    exact ih h.2

private theorem survey_ok {w : List Event} (ph : Phase x i T)
    (matchQ : Samples (q x i T) k (requested w)) :
    (At x i T k (survey finish w).1 → At x i T (k+w.length) safe) ∧
    (At x i T k (survey finish w).2 → At x i T (k+w.length) safe ∨
      Trace (i+10) (run x (T+2*k)) (labels w)) := by
  induction w generalizing k with
  | nil =>
    refine ⟨?_,fun _ => .inr trivial⟩
    intro h
    rw [At,Member,survey,finish,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with off|ok
    · have low := match_bit (k:=k) (b:=false) ph off
      rw [requested,Samples,low] at matchQ
      contradiction
    exact ok
  | cons b w ih =>
    obtain ⟨qbit,u,v⟩ := b
    rw [requested,Samples] at matchQ
    obtain ⟨nxt,branch⟩ := ih matchQ.2
    rw [List.length_cons,show k+(w.length+1)=k+1+w.length by omega]
    have lower (h : At x i T k (read qbit (survey finish w).1)) :=
      nxt (advance ph h matchQ.1)
    refine ⟨lower,fun h => ?_⟩
    rw [At,Member,survey,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with done|seen
    · exact .inl (lower done)
    rw [Nat.testBit_and,Bool.and_eq_true] at seen
    have here := mark_ok (x:=run x (T+2*k)) (i:=i) (l:=u) seen.1
    have odd := pass (x:=x) (i:=i) (t:=T+2*k)
      (a:=pre 18 true (survey finish w).1 ||| (mark v &&& pre 18 true (survey finish w).2))
      seen.2 (ph k).1
    rw [Member,Nat.testBit_or,Bool.or_eq_true] at odd
    have next (m : Nat)
        (h : Member (run x (T+2*k+1)) i 18 (pre 18 true m)) :
        At x i T (k+1) m := by
      rw [At,show T+2*(k+1)=T+2*k+1+1 by omega]
      exact pass h (ph k).2
    rcases odd with done|more
    · exact .inl (nxt (next _ done))
    rw [Nat.testBit_and,Bool.and_eq_true] at more
    rcases branch (next _ more.2) with done|tail
    · exact .inl done
    rw [show T+2*(k+1)=T+2*k+1+1 by omega] at tail
    exact .inr ⟨here,mark_ok more.1,tail⟩

private theorem survey_append (s : Nat × Nat) (a b : List Event) :
    survey s (a++b) = survey (survey s b) a := by
  induction a with
  | nil => rfl
  | cons event w ih =>
    obtain ⟨c,u,v⟩ := event
    rw [List.cons_append,survey,survey,ih]

private theorem delayed (ph : Phase x i T) (h : At x i T k (delay a j)) : At x i T (k+j) a := by
  induction j generalizing k with
  | zero => exact h
  | succ j ih =>
    rw [delay] at h
    rw [show k+(j+1)=k+1+j by omega]
    exact ih (move ph h)

private theorem output (ph : Phase x i T) (late : 15 ≤ k)
    (path : Train (q x i T) k [3,3,3,3,3,3,3,3,5]) :
    At x i T (k+29) safe := by
  have start : At x i T (k-15) (delay (survey finish (first ++ rest)).2 15) := by
    rw [survey_append,last_checked,first_checked,At,Member,full_bit,decide_eq_true (short _ _ _)]
  have h := delayed ph start
  rw [Nat.sub_add_cancel late] at h
  have bits : Samples (q x i T) k (requested (first ++ rest)) := samples path
  rcases (survey_ok (w:=first ++ rest) ph bits).2 h with good|bad
  · exact good
  exact False.elim (reject_ok
    (by rw [impossible,Member,full_bit,decide_eq_true (short _ _ _)]) bad)

private theorem short_exit {ds : List Nat} (ph : Phase x i T) (late : 0 < k)
    (check : back (scan 0 ds) = full 18) (g : Train (q x i T) k ds) : False := by
  have start : At x i T (k-1) (back (scan 0 ds)) := by
    rw [check,At,Member,full_bit,decide_eq_true (short _ _ _)]
  have after := move ph start
  rw [Nat.sub_add_cancel late] at after
  have bad := follow ph after g
  rw [At,Member,Nat.zero_testBit] at bad
  contradiction

end Rule30.Center.Alt.Lock

namespace Rule30.Center.Alt
variable {x : Row} {i z : Int} {T k d : Nat}

/-- On exiting a train of eight threes the prefix enters the same
invariant as after seven fives. In particular no double three can
occur at or beyond the end of this exit. -/
theorem Phase.lock_eight (ph : Phase x i T) (late : 15 ≤ k)
    (path : Train (q x i T) k [3,3,3,3,3,3,3,3,5]) :
    Locked (q x i T) (k+29) :=
  Lock.stable ph (Lock.output ph late path)

theorem Phase.after_three (ph : Phase x i T) (late : 0 < k)
    (g : Gap (q x i T) k 3) (h : Gap (q x i T) (k+3) d) :
    d=3 ∨ d=5 := by
  have b := ph.bounds h
  have two : d ≠ 2 := by
    rintro rfl
    exact Lock.short_exit ph late Lock.ends_three.1 ⟨g,h,h.last⟩
  have four : d ≠ 4 := by
    rintro rfl
    exact Lock.short_exit ph late Lock.ends_three.2 ⟨g,h,h.last⟩
  omega

/-- Eight consecutive threes cannot recur arbitrarily late. Without
entry into the invariant, each such train would have to extend forever,
violating aperiodicity of the response. -/
theorem Phase.no_late_eight (ph : Phase x i T) (edge : Edge x z) :
    ∃ N, ∀ j ≥ N, ¬Train (q x i T) j [3,3,3,3,3,3,3,3] := by
  by_cases reached : ∃ u, Locked (q x i T) u
  · obtain ⟨u,state⟩ := reached
    refine ⟨u,?_⟩
    intro j late h
    exact (state j late).2.1 ⟨h.1,h.2.1,h.2.1.last⟩
  refine ⟨15,?_⟩
  intro j late h
  have train (m : Nat) : Train (q x i T) (j+3*m) [3,3,3,3,3,3,3,3] := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      let s := j+3*m
      have now : Train (q x i T) s [3,3,3,3,3,3,3,3] := ih
      simp only [Train] at now
      obtain ⟨a,b,c,d,e,f,g,h',hit⟩ := now
      obtain ⟨u,next⟩ := ph.next hit
      rw [show j+3*(m+1)=s+3 by unfold s;omega]
      rcases ph.after_three (k:=s+21) (by unfold s;omega) h' next with rfl|rfl
      · exact ⟨b,c,d,e,f,g,h',next,next.last⟩
      exact False.elim (reached ⟨s+29,ph.lock_eight (k:=s) (by unfold s;omega)
        ⟨a,b,c,d,e,f,g,h',next,next.last⟩⟩)
  have periodic (t : Nat) (lo : j ≤ t) :
      q x i T t = decide ((t-j)%3=0) := by
    have g := (train ((t-j)/3)).1
    by_cases eq : (t-j)%3=0
    · rw [decide_eq_true eq]
      exact (show t=j+3*((t-j)/3) by omega) ▸ g.first
    rw [decide_eq_false eq]
    exact g.zeros t (by omega) (by omega)
  obtain ⟨t,lo,ne⟩ := ph.aperiodic edge (d:=3) (by decide) j
  rw [periodic _ (by omega),periodic t lo,show (t+3-j)%3=(t-j)%3 by omega] at ne
  exact ne rfl

end Rule30.Center.Alt

namespace Rule30.Center
open Alt

/-- If the center alternates eventually, its left neighbor eventually
avoids eight consecutive runs of five ones with a single zero between
each pair and zeros at the two ends. -/
theorem center_period_two_no_eight {T : Nat} (rep : Repeats Counter.one 0 T 2) :
    ∃ N, ∀ t ≥ N, ¬Train (leftLow Counter.one 0) t [6,6,6,6,6,6,6,6] := by
  obtain ⟨s,_,_,ph⟩ := phase single rep
  obtain ⟨K,excl⟩ := ph.no_late_eight single
  refine ⟨s+2*K,?_⟩
  intro t late train
  obtain ⟨u,rfl⟩ := ph.left_index (t:=t) (by omega) train.1.first
  exact excl u (by omega) (ph.decode_train (k:=u) [3,3,3,3,3,3,3,3] train)

end Rule30.Center

namespace Rule30.Center.Alt

open Masks Cycle Reverse

/- The width-14 channel suggests two local exclusions among the 3/5
words. Recheck them directly with the existing width-18 reader. Neither
test assumes entry to a component, a lock, or a left edge. -/
namespace Lock

section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

private theorem six_gaps : back (scan 0 [3,5,3,3,5,3]) = full 18 := by decide +kernel

private theorem seven_gaps : scan 0 [5,5,5,3,3,5,3] = full 18 := by decide +kernel
end

end Lock

variable {x : Row} {i : Int} {T k : Nat}

/-- A gap sequence 353353 is impossible from the second low tick on. -/
theorem Phase.no_353353 (ph : Phase x i T) (late : 0 < k) :
    ¬Train (q x i T) k [3,5,3,3,5,3] :=
  Lock.short_exit ph late Lock.six_gaps

/-- Even at the initial low tick, 55533 cannot be followed by 53. -/
theorem Phase.no_5553353 (ph : Phase x i T) :
    ¬Train (q x i T) k [5,5,5,3,3,5,3] := by
  intro path
  have start : Lock.At x i T k (Lock.scan 0 [5,5,5,3,3,5,3]) := by
    rw [Lock.seven_gaps,Lock.At,Member,full_bit,decide_eq_true (short _ _ _)]
  have bad := Lock.follow ph start path
  rw [Lock.At,Member,Nat.zero_testBit] at bad
  contradiction

end Rule30.Center.Alt

namespace Rule30.Center
open Alt

/-- In a period-two tail, the immediate left neighbor must avoid
both of these patterns of distances between consecutive zeros. -/
theorem center_period_two_no_switch_words {T : Nat} (rep : Repeats Counter.one 0 T 2) :
    (∀ t > T+1, ¬Train (leftLow Counter.one 0) t [6,10,6,6,10,6]) ∧
    (∀ t > T, ¬Train (leftLow Counter.one 0) t [10,10,10,6,6,10,6]) := by
  obtain ⟨s,_,hi,ph⟩ := phase single rep
  constructor
  · intro t late train
    obtain ⟨k,rfl⟩ := ph.left_index (t:=t) (by omega) train.1.first
    exact ph.no_353353 (by omega) (ph.decode_train (k:=k) [3,5,3,3,5,3] train)
  · intro t late train
    obtain ⟨k,rfl⟩ := ph.left_index (t:=t) (by omega) train.1.first
    exact ph.no_5553353 (ph.decode_train (k:=k) [5,5,5,3,3,5,3] train)

end Rule30.Center
