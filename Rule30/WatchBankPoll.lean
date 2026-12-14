import Rule30.WatchQueue

/-!
After an arbitrary number of paired updates there are sixteen
continuation codes for the two stored bits. The operation is
selected entirely by pulses still waiting in the left controller.
-/
namespace Rule30.Watched.Control.Store.Banks

open Gates (Op result)

def poll (g : Op) : List Nat :=
  match g.val with
  | 0 => [1]
  | 1 => [1,0]
  | 2 => [4]
  | 3 => [5,3,1,5,3,1,3,0]
  | 4 => [5,3,1,3,1,5]
  | 5 => [3,5,3,1,3,5,3]
  | 6 => [5,3,1,1,4,1,1,3,3,0]
  | 7 => [5,5,7,5,0]
  | 8 => [5,5,7,6]
  | 9 => [5,3,1,1,4,1,1,3,4]
  | 10 => [5,3,1,3,5,3]
  | 11 => [5,3,1,1,4,5,0]
  | 12 => [5,5,3]
  | 13 => [3,0]
  | 14 => [0]
  | _ => [7,0]

def time (g : Op) := (plan (poll g)).length

theorem times : ∀ g : Op, 0<time g ∧ time g≤32 := by decide +kernel

/- When the remaining time is shorter than the known prefix, no
further upper bits are needed. Evaluate each prefix directly. -/
private def shortRun (want : Bool) : List Bool → Nat → Bool
  | [],x => x.testBit 0==want
  | c::cs,x => (c || !x.testBit 0) && shortRun want cs (tick c x)

private theorem short_ok {want : Bool} {x y : Nat} (cs ps : List Bool)
    (h : Match x y (cs.length+1)) (e : shortRun want cs y=true) :
    Gap (build (tape (cs++ps)) x) cs.length (build (tape ps) (feed cs x)) ∧
      (feed cs x).testBit 0=want := by
  induction cs generalizing x y with
  | nil => exact ⟨Gap.refl _,(h 0 (by decide)).trans (beq_iff_eq.mp e)⟩
  | cons c cs ih =>
    rw [shortRun,Bool.and_eq_true] at e
    have k : c=false → x.testBit 0=false := by
      intro t
      rw [h 0 (by omega)]
      simpa only [t,Bool.false_or,Bool.not_eq_true'] using e.1
    obtain ⟨u,v⟩ := ih (h.tick c) e.2
    rw [List.cons_append,tape,List.length_cons,Nat.add_comm,feed]
    exact ⟨(Gap.single _ _ _ k).trans u,v⟩

private def scan (n : Nat) (want : Bool) : List Bool → List Nat → Bool
  | [],s => s.all (fun i => i.testBit 0==want)
  | c::cs,s => if cs.length+1<n then s.all (shortRun want (c::cs))
    else (c || s.all (fun i => !i.testBit 0)) && scan n want cs (expand n c s)

private theorem verified {x n : Nat} {s : List Nat} {want : Bool} (bits tail : List Bool)
    (hn : 0<n) (h : x%2^n∈s) (a : scan n want bits s=true) :
    Gap (build (tape (bits++tail)) x) bits.length (build (tape tail) (feed bits x)) ∧
      (feed bits x).testBit 0=want := by
  induction bits generalizing x s with
  | nil =>
    rw [scan] at a
    exact ⟨Gap.refl _,(initial x n 0 hn).trans (beq_iff_eq.mp (List.all_eq_true.mp a _ h))⟩
  | cons c cs ih =>
    rw [scan] at a
    split at a
    · exact short_ok _ _ ((initial x n).restrict (by simp only [List.length_cons];omega))
        (List.all_eq_true.mp a _ h)
    rw [Bool.and_eq_true] at a
    have safe : c=false → x.testBit 0=false := by
      intro hc
      have e := a.1
      simp only [hc,Bool.false_or,List.all_eq_true,Bool.not_eq_true'] at e
      exact (initial x n 0 hn).trans (e _ h)
    obtain ⟨u,v⟩ := ih (expanded h c) a.2
    rw [List.cons_append,tape,List.length_cons,Nat.add_comm,feed]
    exact ⟨(Gap.single _ _ _ safe).trans u,v⟩

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 8000 in
private theorem proof : ∀ g : Op, ∀ m q : Bool,
    scan (width m) (result g q m) (plan (poll g)) (seeds m q)=true :=
  by decide +kernel

theorem poll_value (g : Op) {x : Nat} {m q : Bool} (h : Tagged x m q) (cs : List Nat) :
    Gap (launch (poll g++cs) x) (time g) (launch cs (feed (plan (poll g)) x)) ∧
    (feed (plan (poll g)) x).testBit 0=result g q m := by
  rw [launch,show plan (poll g++cs)=plan (poll g)++plan cs by simp [plan]]
  exact verified _ _ (by have := lower m;omega) h.seeds (proof g m q)

end Rule30.Watched.Control.Store.Banks
