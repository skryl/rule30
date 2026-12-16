import Rule30.PentaTwinHalf

/-! A single central bit handles either register. Increment and halt
leave this bit at zero. Halt continues in place. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Letter expand numeral zero Program)
open Cell
variable {Q : Type} {op : Two.Instr Q} {r : Bool}

theorem growRun (h : action r op = .grow) (b q : Bool) (w : List Letter) :
    Scan (raw op b) (!b) q (run r w) q (run r (w.flatMap (expand b))) := by
  induction w with
  | nil => exact .nil _
  | cons d w ih =>
    rw [List.flatMap_cons,run.append]
    have e : flow op b (val r d) = .free (fun _ => run r (expand b d)) := by
      simp only [flow,reg,h,effect]
    exact (free e q).append ih

theorem holdRun (h : action r op = .hold) (b q : Bool) (w : List Letter) :
    Scan (raw op b) (!b) q (run r w) q (run r w) := by
  induction w with
  | nil => exact .nil _
  | cons d w ih =>
    have e : flow op b (val r d) = .free (fun _ => [val r d]) := by
      simp only [flow,reg,h,effect]
    exact (free e q).append ih

def Both (op : Two.Instr Q) (r q : Bool) (n : Nat) (t : Bool) (m : Nat) : Prop :=
  Scan (raw op false) true q (part r false n) t (part r false m) ∧
  Scan (raw op true) false t (part r true n) q (part r true m)

theorem grow (h : action r op = .grow) (q : Bool) (n : Nat) :
    Both op r q n q (n+1) := by
  have e (b : Bool) : flow op b (edge r) = .free (fun _ => [edge r]) := by
    simp only [flow,reg,h,effect]
  exact ⟨(growRun h false q (numeral false n)).append (free (e false) q),
    (free (e true) q).append (growRun h true q (numeral true n))⟩

theorem hold (h : action r op = .hold) (q : Bool) (n : Nat) :
    Both op r q n q n := by
  have e (b : Bool) : flow op b (edge r) = .free (fun _ => [edge r]) := by
    simp only [flow,reg,h,effect]
  exact ⟨(holdRun h false q (numeral false n)).append (free (e false) q),
    (free (e true) q).append (holdRun h true q (numeral true n))⟩

theorem test (h : action r op = .test) (n : Nat) :
    Both op r false n (zero n) (n-1) :=
  ⟨Testing.front h n,Testing.back h n⟩

def Through (op : Two.Instr Q) (s : Two.Config Q) (z : Bool) (v : Two.Config Q) : Prop :=
  Scan (raw op false) true false (half s false) z (half v false) ∧
  Scan (raw op true) false z (half s true) false (half v true)

theorem through {s v : Two.Config Q} {t z : Bool}
    (x : Both op false false s.x t v.x) (y : Both op true t s.y z v.y) :
    Through op s z v :=
  ⟨x.1.append y.1,y.2.append x.2⟩

theorem crosses (p : Program Q) (s : Two.Config Q) :
    Through (p s.pc) s (flag s (p s.pc)) (Two.step p s) := by
  unfold Two.step
  cases e : p s.pc with
  | incX j => exact through (grow rfl _ _) (hold rfl _ _)
  | incY j => exact through (hold rfl _ _) (grow rfl _ _)
  | halt => exact through (hold rfl _ _) (hold rfl _ _)
  | decX j k =>
    dsimp only
    by_cases h : s.x=0
    · rw [if_pos h]
      apply through (t:=zero s.x)
      · simpa only [h,Nat.zero_sub] using test (op:=.decX j k) (r:=false) rfl s.x
      exact hold rfl _ _
    rw [if_neg h]
    exact through (test rfl _) (hold rfl _ _)
  | decY j k =>
    dsimp only
    by_cases h : s.y=0
    · rw [if_pos h]
      apply through (t:=false) (hold rfl _ _)
      simpa only [h,Nat.zero_sub,flag] using test (op:=.decY j k) (r:=true) rfl s.y
    rw [if_neg h]
    exact through (hold rfl _ _) (test rfl _)

end Rule30.Penta.Twin
