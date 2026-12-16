import Rule30.PentaTwinCore

/-! Exactly the active test changes the through bit on either half. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Letter expand numeral zero)
open Counter.Letter Cell
variable {Q : Type} {op : Two.Instr Q} {r b : Bool} {c : Cell}

theorem run.append (r : Bool) (w v : List Letter) : run r (w++v) = run r w ++ run r v :=
  List.map_append

theorem free {f : Bool → List Cell} (h : flow op b c = .free f) (q : Bool) :
    Scan (raw op b) (!b) q [c] q (f q) := by
  have e : (raw op b).move q c = q := by simp [raw,h,Flow.move]
  have r : Scan (raw op b) (!b) ((raw op b).move q c) [] q [] := by rw [e];exact .nil _
  have a := Scan.cons (a:=c) rfl rfl (by simp [raw,h,Flow.ok]) r
  simpa only [raw,h,Flow.output,List.append_nil] using a

theorem jump {q : Bool} (h : flow op b c = .jump q) :
    Scan (raw op b) (!b) q [c] (!q) [] := by
  have e : (raw op b).move q c = !q := by simp [raw,h,Flow.move]
  have r : Scan (raw op b) (!b) ((raw op b).move q c) [] (!q) [] := by rw [e];exact .nil _
  have a := Scan.cons (a:=c) (q:=q) rfl rfl (by simp [raw,h,Flow.ok]) r
  simpa only [raw,h,Flow.output,List.append_nil] using a

def Testing (op : Two.Instr Q) (r : Bool) := action r op = .test

theorem Testing.left (h : Testing op r) (b : Bool) :
    Scan (raw op b) (!b) b [val r L] (!b) [] :=
  jump (by change action r op = .test at h; simp only [flow,reg,h,effect])

theorem Testing.right (h : Testing op r) (b : Bool) :
    Scan (raw op b) (!b) (!b) [val r R] b [] := by
  have e : flow op b (val r R) = .jump (!b) := by
    change action r op = .test at h
    simp only [flow,reg,h,effect]
  simpa using jump e

theorem Testing.u (h : Testing op r) (b q : Bool) :
    Scan (raw op b) (!b) q [val r U] q [val r (if q then R else L)] := by
  change action r op = .test at h
  exact free (f:=fun t => [val r (if t then R else L)]) (by simp only [flow,reg,h,effect]) q

theorem Testing.v (h : Testing op r) (b q : Bool) :
    Scan (raw op b) (!b) q [val r V] q [val r (if q then V else U)] := by
  change action r op = .test at h
  exact free (f:=fun t => [val r (if t then V else U)]) (by simp only [flow,reg,h,effect]) q

theorem Testing.restore (h : Testing op r) (b q : Bool) :
    Scan (raw op b) (!b) q [edge r] q (Twin.restore r b q) := by
  change action r op = .test at h
  exact free (f:=Twin.restore r b) (by simp only [flow,reg,h,effect]) q

theorem Testing.letter (h : Testing op r) (b : Bool) (d : Letter) :
    Scan (raw op b) (!b) false (run r (expand b d)) false [val r d] := by
  cases b <;> cases d
  · exact h.u false false
  · exact ((h.left false).append (h.u false true)).append (h.right false)
  · exact h.v false false
  · exact ((h.left false).append (h.v false true)).append (h.right false)
  · exact h.u true false
  · exact ((h.right true).append (h.u true true)).append (h.left true)
  · exact h.v true false
  · exact ((h.right true).append (h.v true true)).append (h.left true)

theorem Testing.decode (h : Testing op r) (b : Bool) (w : List Letter) :
    Scan (raw op b) (!b) false (run r (w.flatMap (expand b))) false (run r w) := by
  induction w with
  | nil => exact .nil _
  | cons d w ih =>
    rw [List.flatMap_cons,run.append]
    exact (h.letter b d).append ih

theorem Testing.front (h : Testing op r) (n : Nat) :
    Scan (raw op false) true false (part r false n) (zero n) (part r false (n-1)) := by
  cases n with
  | zero => exact (h.left false).append (h.restore false true)
  | succ n => exact (h.decode false (numeral false n)).append (h.restore false false)

theorem Testing.back (h : Testing op r) (n : Nat) :
    Scan (raw op true) false (zero n) (part r true n) false (part r true (n-1)) := by
  cases n with
  | zero => exact (h.restore true true).append (h.left true)
  | succ n => exact (h.restore true false).append (h.decode true (numeral true n))

end Rule30.Penta.Twin
