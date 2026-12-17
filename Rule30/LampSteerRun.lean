import Rule30.LampSteerChecked
import Rule30.LampSteerSuffix
import Rule30.LampSteerReach
import Rule30.LampSteerPins

/-!
After 29 passes, sites 79 and 84 of the rewritten word determine
which branch the machine takes. The observer watches only site zero.
-/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable (g : Op) (a : Input) (high : Nat)

/-- The memory contents after the common prefix of the computation. -/
def memory := word (initial g a high) 29
def stage := run (board g a high) 319
def rounds := 29 + count (memory g a high)

theorem path :
    live (initial g a high) 29 ∧
    more (memory g a high) = (routes g).testBit a.val ∧
    checks (answer g a) (memory g a high) = true := by
  have h := scanned ((extend g a high).trans (checked g a))
  simpa only [memory,Bool.and_eq_true,beq_iff_eq] using h

theorem ready : Ready (stage g a high) 48 (memory g a high) :=
  ((prepared 19 _).passes (by decide) (path g a high).1).1

theorem flags :
    stage g a high 79 = (memory g a high).testBit 1 ∧
    stage g a high 84 = (memory g a high).testBit 6 :=
  ⟨(ready g a high).data 1,(ready g a high).data 6⟩

theorem branch :
    rounds g a high =
      if stage g a high 79 then 29 else if stage g a high 84 then 36 else 30 := by
  rw [(flags g a high).1,(flags g a high).2,rounds,count]
  cases (memory g a high).testBit 1 <;> cases (memory g a high).testBit 6 <;> rfl

theorem early (h : rounds g a high ≠ 36) :
    answer g a = !(stage g a high 79) := by
  rw [rounds,count] at h
  have c := (path g a high).2.2
  rw [checks,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at c
  have a1 := c.1.1.1
  rw [(flags g a high).1]
  unfold more at a1
  cases p : (memory g a high).testBit 1 <;>
    cases q : (memory g a high).testBit 6 <;>
      cases r : answer g a <;> simp_all

private theorem join {w n k : Nat} {f : Nat → Bool} (l : live w n)
    (r : scan f k (word w n) = true) : scan f (n+k) w = true := by
  induction n generalizing w with
  | zero => rw [Nat.zero_add];exact r
  | succ n ih =>
    have q : trigger w ≠ true := l 0 (by omega)
    have f : live (advance w) n := fun j hj => l (j+1) (by omega)
    rw [Nat.succ_add,scan,Bool.and_eq_true]
    exact ⟨by simp [q],ih f r⟩

theorem landed :
    scan (landing (answer g a)) (rounds g a high) (initial g a high) = true := by
  obtain ⟨l,_,c⟩ := path g a high
  rw [checks,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at c
  exact join l c.1.1.2

private theorem settled_of_landing {n w : Nat} {b : Bool} (h : scan (landing b) n w = true) :
    reaches w n b = true := by
  induction n generalizing w with
  | zero =>
    rw [scan,landing,Bool.and_eq_true] at h
    exact h.1
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [reaches,scan,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem finished :
    reaches (initial g a high) (rounds g a high) (answer g a) = true :=
  settled_of_landing (landed g a high)

theorem landingPrefix (on : answer g a=true) :
    word (initial g a high) (rounds g a high) % 128 = 83 := by
  have c := (scanned (landed g a high)).2
  rw [on,landing,Bool.and_eq_true] at c
  simpa using c.2

theorem accepts : heard (board g a high) ↔ answer g a=true :=
  exactReach (prepared _ _) (by decide) (finished g a high)

theorem decision :
    let k := rounds g a high
    run (board g a high) (11*k+11) (46+↑k) = answer g a ∧
    (answer g a = false → word (initial g a high) k % 4 = 2) ∧
    (∀ t<11*k, ¬reports (run (board g a high) t)) ∧
    (∀ t, matchAt (board g a high) t → 11*k+11 ≤ t+11) := by
  have e := endpoint (prepared 19 _) (by decide) (finished g a high)
  rw [show (19:Int)+↑(rounds g a high)+27=46+↑(rounds g a high) by omega] at e
  exact e

/-- Each intervening pass stores a fresh complete word. -/
theorem passes {i : Nat} (l : i ≤ rounds g a high) :
    Ready (run (board g a high) (11*i)) (19+↑i) (word (initial g a high) i) :=
  ((prepared 19 _).passes (by decide)
    (show live (initial g a high) i from
      fun k hk => (scanned (finished g a high)).1 k (by omega))).1

theorem growth {i n : Nat} (l : i ≤ rounds g a high) (last : Watched.Top (initial g a high) n) :
    let x := run (board g a high) (11*i)
    let j : Int := 49+↑i
    x (j+↑(n+10*i))=true ∧ ∀ m>n+10*i, x (j+↑m)=false := by
  have r := (passes g a high l).data
  rw [show (19:Int)+↑i+30=49+↑i by omega] at r
  have e := Quick.Seven.Library.Steer.Motor.grows last i
  exact ⟨(r _).trans e.1,fun _ h => (r _).trans (e.2 _ h)⟩

end Rule30.LampSteer
