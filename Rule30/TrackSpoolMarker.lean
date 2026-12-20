import Rule30.TrackSpoolPulse
import Rule30.TrackSpoolChoice
import Rule30.Loop

/-! One fixed three-cell alarm. An unaltered carrier stays silent.
An initial 00 instead of 01 releases the westbound marker. Its first
hit is proved on every tick, including the two intervening phases. -/
namespace Rule30.TrackSpool.Pulse
set_option Elab.async false

def mark (x : Row) (j : Int) :=
  x (j-2)=false ∧ x (j-1)=false ∧ x j=false
def hit (x : Row) := mark x 0
def reports (x : Row) (t : Nat) :=
  hit (run x t) ∧ ∀ k<t,¬hit (run x k)

theorem base_next (z : Int) : step (base z)=base (z+3) := by
  funext i
  rw [step,localRule]
  unfold base
  rw [show (z-(i-1))%5=((z-i)%5+1)%5 by omega,show (z-(i+1))%5=((z-i)%5-1)%5 by omega,
    show (z+3-i)%5=((z-i)%5+3)%5 by omega]
  generalize h : (z-i)%5=r
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega with e|e|e|e|e <;> rw [e] <;> decide

theorem travel (z : Int) (t : Nat) : run (base z) t=base (z+3*t) := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run,ih,base_next,show z+3*t+3=z+3*↑(t+1:Nat) by omega]

theorem quiet (z i : Int) (t : Nat) : ¬mark (run (base z) t) i := by
  rw [travel,mark]
  simp only [base,decide_eq_false_iff_not]
  omega

theorem live (z : Int) : input z true=base z := by
  funext i
  rw [input]
  split
  · rename_i h;rw [base,decide_eq_true (by omega)]
  split
  · rename_i h;rw [base,decide_eq_false (by omega)];rfl
  rfl

def atSite (x : Row) (z i : Int) := x (z+i)

theorem translated (x : Row) (z : Int) (t : Nat) (i : Int) :
    run (atSite x z) t i=run x t (z+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show z+(i-1)=z+i-1 by omega,Int.add_assoc]

theorem launch (z : Int) : Loop.Prefix (atSite (input z false) z) := by
  intro i hi
  rw [atSite,input,if_neg (show z+i≠z+2 by omega),Loop.marker]
  by_cases a : i= -2
  · rw [a,if_pos (by omega),if_neg (by decide),if_pos rfl]
  rw [if_neg (by omega),base]
  by_cases b : i= -1
  · rw [if_pos b,decide_eq_true (by omega)]
  rw [if_neg b,if_neg a,Loop.bg]
  apply decide_eq_decide.mpr
  omega

variable {x : Row}

theorem follows (h : Loop.Prefix x) (k : Nat) : Loop.Prefix (Loop.frame x k) := by
  induction k with
  | zero => simpa [Loop.Prefix,Loop.frame,run] using h
  | succ k ih => rw [Loop.frame_succ];exact ih.next

theorem pure (h : Loop.Prefix x) (t : Nat) (i : Int) (l : i+t≤ -3) :
    run x t i=run (base 0) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,h _ (by omega),Loop.marker,if_neg (by omega),if_neg (by omega),Loop.bg,base]
    apply decide_eq_decide.mpr
    omega
  | succ t ih => rw [run,run,step,step,ih _ (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem premature (h : Loop.Prefix x) (i : Int) (l : i≤ -3) (r : Nat) (lt : r<3) :
    ¬mark (run x r) i := by
  by_cases d : i+r≤ -3
  · rw [mark,pure h _ _ (by omega),pure h _ _ (by omega),pure h _ i d]
    exact quiet _ _ _
  unfold Loop.Prefix at h
  rcases show (i= -3 ∧ r=1) ∨ (i= -3 ∧ r=2) ∨ (i= -4 ∧ r=2) by omega with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    simp (disch := decide) only [mark,run,step,h]
    decide

theorem arrival (h : Loop.Prefix x) : mark x (-2) := by
  unfold Loop.Prefix at h
  simp (disch := decide) only [mark,h]
  decide

theorem first {x : Row} {d : Nat} (h : Loop.Prefix (atSite x (d+2))) :
    reports x (3*d) := by
  constructor
  · have a := arrival (follows h d)
    simp only [mark,Loop.frame,translated] at a
    rw [hit,mark]
    rw [show (↑d:Int)+2+(-2-2-↑d)=0-2 by omega,show (↑d:Int)+2+(-2-1-↑d)=0-1 by omega,
      show (↑d:Int)+2+(-2-↑d)=0 by omega] at a
    exact a
  intro t lt
  let k := t/3
  let r := t%3
  let i : Int := ↑k-(↑d+2)
  have a := premature (follows h k) i (by unfold i k;omega) r (by unfold r;omega)
  rw [hit,mark]
  simp only [mark,Loop.frame_run,translated] at a
  rw [show 3*k+r=t by unfold k r;omega] at a
  rw [show ↑d+2+(i-2-↑k)=0-2 by unfold i;omega,
    show ↑d+2+(i-1-↑k)=0-1 by unfold i;omega,
    show ↑d+2+(i-↑k)=0 by unfold i;omega] at a
  exact a

theorem alarm (n d : Nat) (b : Bool) :
    (∃ t,hit (run (input (d+2) b) t)) ↔ Halts CTS.next CTS.halted (Choice.input n b) := by
  rw [Choice.halt]
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(first (d:=d) (launch _)).1⟩⟩
  rw [live]
  exact ⟨by rintro ⟨t,h⟩;exact False.elim (quiet _ _ _ h),by intro;contradiction⟩

end Rule30.TrackSpool.Pulse
