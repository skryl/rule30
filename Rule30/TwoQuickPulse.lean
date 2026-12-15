import Rule30.TwoQuickSimulation

/-!
Both rates reach a final common countdown. Its length is unbounded.
An ordinary execution has one possible pulse time. Inverting the
Y decision on site 7 reverses the answer at that same time.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

def gap (w : Stock) (n : Nat) :=
  480*n+(240+(480*w.base+(720*w.bonus+(240+240*w.bonus))))
def lead (x y : Nat) := 240+gap (stock x y) x
def date (x y : Nat) := 240*((script x y).length-1)+77

theorem date_eq (x y : Nat) :
    date x y=lead x y+240*(stock x y).base+77 := by
  rw [date,size]
  simp only [lead,gap,stock]
  omega

theorem settle {r : Row} {w : Stock} {n : Nat} {v : Bool} (a : Forward r w n v) :
    Silent r (gap w n) ∧ Ready (countdown w.base) (!v) (run r (gap w n)) := by
  have h := a.ready
  rw [send,ret] at h
  obtain ⟨s,q⟩ := h.plain
  obtain ⟨t,g⟩ := q.wait
  obtain ⟨u,j⟩ := g.plain
  obtain ⟨p,k⟩ := j.loans
  obtain ⟨b,l⟩ := k.wait
  obtain ⟨c,d⟩ := Ready.final (m:=w.bonus) (n:=w.base) l
  rw [odd,decide_eq_true w.odd,Bool.xor_true] at d
  refine ⟨s.add (t.add (u.add (p.add (b.add c)))),?_⟩
  rw [gap,run_add,run_add,run_add,run_add,run_add]
  exact d

theorem common (x y : Nat) (e : Bool) :
    Silent (changed x y e) (lead x y-60) ∧
      Ready (countdown (stock x y).base) (!(mode y e))
        (run (changed x y e) (lead x y-60)) := by
  obtain ⟨s,a⟩ := opening x y e
  obtain ⟨t,q⟩ := settle a
  rw [show lead x y-60=180+gap (stock x y) x by unfold lead;omega,run_add]
  exact ⟨s.add t,q⟩

theorem decision (x y : Nat) (e : Bool) :
    (!(mode y e))=odd (stock x y).base ↔ odd (x+y)=e := by
  cases y with
  | zero => cases e <;> simp [mode,stock,odd]
  | succ y =>
    rw [← Nat.add_assoc,odd_succ]
    cases e <;> simp [mode,stock]

theorem edited_pulse (x y : Nat) (e : Bool) (t : Nat) :
    watch.fires (run (changed x y e) t) ↔
      60+t=date x y ∧ odd (x+y)=e := by
  obtain ⟨s,q⟩ := common x y e
  rw [date_eq]
  by_cases l : t<lead x y-60
  · exact iff_of_false (s _ l) (by omega)
  have m : 60≤lead x y := by unfold lead;omega
  rw [show t=(lead x y-60)+(t-(lead x y-60)) by omega,run_add,q.pulse,decision]
  exact and_congr (by omega) .rfl

theorem pulse (x y t : Nat) :
    watch.fires (run (board x y) t) ↔ t=date x y ∧ (x+y)%2=0 := by
  by_cases l : t<60
  · have h := installed x y
    rw [script] at h
    exact iff_of_false (h.go.1 _ (by omega)) (by unfold date;omega)
  rw [show t=60+(t-60) by omega,run_add,show run (board x y) 60=changed x y false by rfl,
    edited_pulse,odd,decide_eq_false_iff_not]
  omega

theorem classification (x y : Nat) :
    Halts (Two.step program) (stopped program) (source x y) ↔ (x+y)%2=0 := by
  rw [correct,encoded]
  simp only [Detector.eventually,pulse,exists_eq_left]

theorem opposite (x y : Nat) :
    watch.eventually (changed x y true) ↔ ¬watch.eventually (board x y) := by
  have p : 60≤date x y := by unfold date;omega
  simp only [Detector.eventually,edited_pulse,pulse,odd,decide_eq_true_eq,exists_eq_left]
  exact ⟨fun ⟨_,_,e⟩ => by omega,fun e => ⟨date x y-60,by omega,by omega⟩⟩

theorem branch_inverts (x y : Nat) :
    Halts (Two.step program) (stopped program) (branch x y true) ↔
      ¬Halts (Two.step program) (stopped program) (source x y) := by
  rw [redirected,opposite,correct,encoded]

end Rule30.Two.Quick
