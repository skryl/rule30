import Rule30.DoubleRouteAlarmCore

/-!
With a dark boundary the right half-line advances by inserting a
zero after each sweep. Check every possible first report up to a
common deadline. An alternating prefix then rules out later matches
for arbitrarily large gaps between the two reports.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Rotor.Front.Pair.Compass.Switch (Strip)
open Guard

def delay (w d : Bool) (t : Fin 4) : Option Nat :=
  if t=1 ∧ d then some (if w then 188 else 146)
  else if t=2 ∧ w then some (if d then 169 else 133)
  else none

/-- The destination of the first write is a single cell at site 71. -/
def flipped (v : Nat) := fill v 65 ^^^ 2^71

def alt : Nat := 0xaaaaaaaaaaaaaaaa

private theorem stable {x : Nat} (h : x%2^64=alt) : 2*H x%2^64=alt := by
  obtain ⟨v,e⟩ := extend (w:=64) h 1
  have a := H_low (m:=63) (by decide) e
  have b : 2*H (alt+2^64*v.val)%2^64=alt :=
    (show ∀ i : Fin 2, 2*H (alt+2^64*i.val)%2^64=alt by decide) v
  omega

private theorem settled {x : Nat} (h : x%2^64=alt) (k : Nat) :
    fill x k%2^65≠target := by
  have a : fill x k%2^64=alt := by
    induction k with
    | zero => exact h
    | succ k ih => exact stable ih
  unfold alt at a
  unfold target
  omega

private def check (y : Option Nat) (x i : Nat) : Nat → Bool
  | 0 => decide (x%2^64=alt)
  | n+1 => decide (x%2^65=target ↔ y=some i) && check y (2*H x) (i+1) n

private theorem shifted (x k : Nat) : fill x (k+1)=fill (2*H x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fill,ih];rfl

private theorem exact_check {y : Option Nat} {x i n : Nat} (h : check y x i n=true) (k : Nat) :
    fill x k%2^65=target ↔ k<n ∧ y=some (i+k) := by
  induction n generalizing x i k with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    exact iff_of_false (settled h k) (by omega)
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => simpa only [fill,Nat.add_zero,Nat.zero_lt_succ,true_and] using h.1
    | succ k =>
      rw [shifted,ih h.2,Nat.succ_lt_succ_iff,show i+1+k=i+(k+1) by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem table : ∀ (w d : Bool) (t : Fin 4), (t=1 ∨ t=2) →
    let v := packet w d t
    check (delay w d t) v 0 209=true ∧
    (fill v 65).testBit 1=true ∧
    check (if t=1 ∧ w ∧ d=false then some 137 else none) (flipped v) 65 144=true := by
  decide +kernel

/-- Single-step insertion along the physical run. -/
theorem dark_strip {x : Row} {v : Nat} (h : Strip x 0 v) (k : Nat)
    (low : ∀ j : Nat, 0<j → j≤k → run x j 0=false) :
    Strip (run x k) 0 (fill v k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := strip_after (ih (fun j p l => low j p (by omega))) 1
    rw [← run_add] at a
    intro i
    cases i with
    | zero =>
      rw [Int.natCast_zero,Int.zero_add,low _ (by omega) (by omega),fill,Nat.testBit_zero,
        decide_eq_false (by omega)]
    | succ i =>
      have e := Span.insert (fill v k) 0 (by decide)
      unfold Span at e
      rw [Nat.add_zero] at e
      rw [fill,show i+1=1+i by omega,← Nat.testBit_shiftRight,← e,← a]
      congr 1;omega

theorem gap {x : Row} {w d : Bool} {t : Fin 4} (h : Strip x 0 (packet w d t))
    (e : t=1 ∨ t=2) (k : Nat) (low : ∀ j : Nat, 0<j → j≤k → run x j 0=false) :
    detector.fires (run x k) ↔ k<209 ∧ delay w d t=some k := by
  rw [matches_word (dark_strip h k low),exact_check (table w d t e).1,Nat.zero_add]

/-- On a dark interval a high at site one locks in. A disturbance
strictly to the right cannot change this fact or the boundary. -/
theorem shield {x y : Row} (west : ∀ i≤0, y i=x i) (b : y 1=true ∧ x 1=true)
    (k : Nat) (low : ∀ j : Nat, j<k → run x j 0=false) :
    (∀ i≤0, run y k i=run x k i) ∧ run y k 1=true ∧ run x k 1=true := by
  induction k with
  | zero => exact ⟨west,b⟩
  | succ k ih =>
    obtain ⟨f,g,u⟩ := ih (fun j l => low j (by omega))
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [run,run,step,step,f _ (by omega),f _ hi]
      by_cases z : i=0
      · subst i; rw [Int.zero_add,g,u]
      rw [f _ (by omega)]
    · change (run y k 0 ^^ (run y k 1 || run y k 2))=true
      rw [f _ (by decide),low _ (by omega),g];rfl
    · change (run x k 0 ^^ (run x k 1 || run x k 2))=true
      rw [low _ (by omega),u];rfl

theorem pinned {x : Row} {w d : Bool} {t : Fin 4} (h : Strip x 0 (packet w d t))
    (e : t=1 ∨ t=2) (low : ∀ j : Nat, 0<j → j≤65 → run x j 0=false) :
    run x 65 1=true :=
  (dark_strip h 65 low 1).trans (table w d t e).2.1

/-- A physical flip of the written Toffoli target. -/
def edit (x : Row) := put (run x 65) 71 (!(run x 65 71))

theorem altered {x : Row} {w d : Bool} {t : Fin 4} (h : Strip x 0 (packet w d t))
    (e : t=1 ∨ t=2) (k : Nat) (low : ∀ j : Nat, 0<j → j≤65+k → run x j 0=false) :
    detector.fires (run (edit x) k) ↔ t=1 ∧ w=true ∧ d=false ∧ k=72 := by
  have a := dark_strip h 65 (fun j p l => low j p (by omega))
  have b : Strip (edit x) 0 (flipped (packet w d t)) := by
    intro i
    rw [edit,put,flipped,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases u : i=71
    · subst i
      have g : run x 65 71=(fill (packet w d t) 65).testBit 71 := a 71
      rw [if_pos (by decide),g,decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),a,decide_eq_false (Ne.symm u),Bool.xor_false]
  have c : run x 65 1=true := (a 1).trans (table w d t e).2.1
  have kept (j : Nat) (l : j≤k) : run (edit x) j 0=false := by
    have eq := shield (x:=run x 65) (y:=edit x)
      (fun i hi => by rw [edit,put,if_neg (by omega)]) ⟨c,c⟩ j
      (fun z hz => by rw [← run_add];exact low _ (by omega) (by omega))
    rw [eq.1 0 (by decide),← run_add,low _ (by omega) (by omega)]
  rw [matches_word (dark_strip b k (fun j _ l => kept j l)),
    exact_check (table w d t e).2.2]
  split
  · rename_i p
    rw [Option.some.injEq]
    constructor
    · intro f
      exact ⟨p.1,p.2.1,p.2.2,by omega⟩
    rintro ⟨_,_,_,rfl⟩
    decide
  rename_i p
  exact iff_of_false (fun f => Option.noConfusion f.2)
    (fun f => p ⟨f.1,f.2.1,f.2.2.1⟩)

end Rule30.Double.Route.Toffoli.Alarm
