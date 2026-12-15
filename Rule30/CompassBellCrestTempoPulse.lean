import Rule30.CompassBellCrestTempoAdvance

namespace Rule30.HiddenTile.Difference.Pivot.Tempo
open Ruler (frame)

def sees (x : Row) (j : Int) (t : Nat) :=
  Strip (run x t) (j-↑(6*t/13)-3) 5 6
def offset (t : Nat) := 21-t-6*t/13
def view (q : Phase) := 2^24*q.word+0xc07ffe

set_option maxHeartbeats 6000000 in
theorem pulse (q : Phase) : ∀t : Fin 13,
    ((∀i : Fin 5,(Pace.roll (view q) t.val).testBit (offset t.val+i.val) =
          (6:Nat).testBit i.val) ↔ t.val=0 ∧ q.prompt=true) := by
  cases q <;> (try rename_i b;cases b) <;> decide +kernel

variable {x : Row} {j : Int} {q : Phase} {s : Bool}

theorem Active.view (p : Active x j q) (t : Nat) :
    Strip (frame x t) (j-24) (34-2*t) (Pace.roll (Tempo.view q) t) := by
  induction t with
  | zero =>
    rw [Ruler.origin];exact Pace.join (l:=24) p.1.last24 p.2 (by decide)
  | succ t ih =>
    rw [show 34-2*(t+1)=34-2*t-2 by omega]
    exact ih.next

theorem Active.early (p : Active x j q) (t : Nat) (l : t<13) :
    sees x j t ↔ t=0 ∧ q.prompt=true := by
  rw [←show (∀i : Fin 5,(Pace.roll (Tempo.view q) t).testBit (offset t+i.val) =
          (6:Nat).testBit i.val) ↔ t=0 ∧ q.prompt=true from pulse q ⟨t,l⟩]
  have e (i : Nat) (hi : i<5) :
      run x t (j-↑(6*t/13)-3+↑i)=(Pace.roll (Tempo.view q) t).testBit (offset t+i) := by
    have a := p.view t (offset t+i) (by unfold offset;omega)
    rwa [frame,show j-24+↑(offset t+i)+↑t=j-↑(6*t/13)-3+↑i by unfold offset;omega] at a
  constructor
  · intro w i
    exact (e i i.isLt).symm.trans (w i i.isLt)
  intro w i hi
  exact (e i hi).trans (w ⟨i,hi⟩)

theorem sees_shift (x : Row) (j : Int) (k t : Nat) :
    sees x j (13*k+t) ↔ sees (run x (13*k)) (j-6*↑k) t := by
  rw [sees,sees,run_add,show j-↑(6*(13*k+t)/13)=j-6*↑k-↑(6*t/13) by omega]

theorem sees_next (x : Row) (j : Int) (t : Nat) :
    sees x j (13+t) ↔ sees (run x 13) (j-6) t := by
  simpa using sees_shift x j 1 t

def beats (s : Bool) : Nat := if s then 4 else 3
def delay (s : Bool) := 13*beats s
def distance (s : Bool) : Int := 6*↑(beats s)

theorem cycle (p : Active x j (.start s)) :
    Active (run x (delay s)) (j-distance s) (.start s) := by
  cases s
  · have h := p.next.next.next
    rw [←run_add,←run_add,show j-6-6-6=j-distance false by unfold distance beats;simp;omega] at h
    exact h
  have h := p.next.next.next.next
  rw [←run_add,←run_add,←run_add,
    show j-6-6-6-6=j-distance true by unfold distance beats;simp;omega] at h
  exact h

theorem first (p : Active x j (.start s)) (t : Nat) (l : t<delay s) :
    sees x j t ↔ t=0 := by
  by_cases a : t<13
  · rw [p.early t a]; simp [Phase.prompt]
  rw [show t=13+(t-13) by omega,sees_next]
  by_cases b : t-13<13
  · rw [p.next.early (t-13) b]; simp [Phase.step,Phase.prompt]
  rw [show t-13=13+(t-26) by omega,sees_next]
  by_cases c : t-26<13
  · rw [p.next.next.early (t-26) c];simp [Phase.step,Phase.prompt]
  have u : s=true := by
    cases s
    · change t<39 at l;omega
    rfl
  subst s
  change t<52 at l
  rw [show t-26=13+(t-39) by omega,sees_next,p.next.next.next.early _ (by omega)]
  simp [Phase.step,Phase.prompt]

theorem recurring (p : Active x j (.start s)) (n : Nat) :
    Active (run x (delay s*n)) (j-distance s*↑n) (.start s) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,run] using p
  | succ n ih =>
    rw [Nat.mul_succ,run_add,Int.natCast_succ,Int.mul_add,Int.mul_one,
      show j-(distance s*↑n+distance s)=j-distance s*↑n-distance s by omega]
    exact cycle ih

theorem exact (p : Active x j (.start s)) (t : Nat) :
    sees x j t ↔ t%delay s=0 := by
  have l : 0<delay s := by cases s <;> decide
  have h := first (recurring p (t/delay s)) (t%delay s) (Nat.mod_lt _ l)
  have f := sees_shift x j (beats s*(t/delay s)) (t%delay s)
  rw [←Nat.mul_assoc,←delay,Int.natCast_mul,←Int.mul_assoc,←distance,
    Nat.div_add_mod] at f
  exact f.trans h

end Rule30.HiddenTile.Difference.Pivot.Tempo
