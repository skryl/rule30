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

private theorem enter {ds : List Nat} (ph : Phase x i T)
    (test : scan safe ds = full 18) (path : Train (q x i T) k ds) :
    Locked (q x i T) (k+ds.sum) := by
  have start : At x i T k (scan safe ds) := by
    rw [test,At,Member,full_bit,decide_eq_true (short _ _ _)]
  have all (m : Nat) : At x i T (k+ds.sum+m) safe := by
    induction m with
    | zero => exact follow ph start path
    | succ m ih => exact move ph (subset ih closed)
  intro j late
  have h := all (j-(k+ds.sum))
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
