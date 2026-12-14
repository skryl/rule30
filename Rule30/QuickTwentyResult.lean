import Rule30.QuickTwentyLayout

/-!
At every distance, the same physical extra instruction appears
in exactly one of the first two cycles. The two NANDs responsible
for that timing compute the selected function and its complement.
Every later pair of cycles includes at least one such instruction.
-/
namespace Rule30.Quick.Seven.Repeater
open Twenty (Runs Report token latch stage Decision answer Gate)

structure Programmed (z : Row) (d : Nat) (r : Bool) : Prop where
  quiet : ∀ t, t<d → NoSignal (run z t)
  start : Runs (run z d)
  pair : answer (run z d)=r ∧ answer (run z (d+20))=(!r)

def extraTime (d : Nat) (r : Bool) := if r then d+9 else d+29

variable {z : Row} {d : Nat} {r : Bool}

theorem Programmed.main (a : Programmed z d r) (t : Nat) :
    (token true).fires (run z t) ↔ d≤t ∧ (t-d)%20=1 := by
  by_cases l : t<d
  · exact iff_of_false ((a.quiet _ l).1 true) (by omega)
  have h := a.start.primary (t-d)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at h
  rw [h,and_iff_right (by omega : d≤t)]

theorem Programmed.extra (a : Programmed z d r) (t : Nat) :
    (token false).fires (run z t) ↔ d≤t ∧ (t-d)%20=9 ∧
      answer (run z (d+20*((t-d)/20)))=true := by
  by_cases l : t<d
  · exact iff_of_false ((a.quiet _ l).1 false) (by omega)
  have h := a.start.additional (t-d)
  rw [←run_add,←run_add,Nat.add_sub_of_le (by omega)] at h
  rw [h,and_iff_right (by omega : d≤t)]

theorem Programmed.first (a : Programmed z d r) (t : Nat) (l : t<d+40) :
    (token false).fires (run z t) ↔ t=extraTime d r := by
  rw [a.extra]
  by_cases h : t<d+20
  · rw [show (t-d)/20=0 by omega,Nat.mul_zero,Nat.add_zero,a.pair.1]
    cases r <;> simp [extraTime] <;> omega
  rw [show (t-d)/20=1 by omega,Nat.mul_one,a.pair.2]
  cases r <;> simp [extraTime] <;> omega

theorem Programmed.instructions (a : Programmed z d r) (k : Nat) :
    ∃ i, Decision (run z (d+20*k)) i := by
  rw [run_add]
  exact a.start.decision k

theorem Programmed.frequent (a : Programmed z d r) (k : Nat) :
    ∃ j, k≤j ∧ j<k+2 ∧ (token false).fires (run z (d+20*j+9)) ∧
      Gate (run z (d+20*j+8)) := by
  obtain ⟨j,l,h,w,s⟩ := a.start.gates k
  rw [←run_add,←Nat.add_assoc] at w s
  exact ⟨j,l,h,w,s⟩

theorem Programmed.data (a : Programmed z d r) (k : Nat) :
    ∃ i, (∀ t, t<20 → ∀ j, (latch j).fires (run z (d+20*k+t)) ↔ t=stage i ∧ j=i) ∧
      run z (d+20*k+stage i) 2=answer (run z (d+20*k)) ∧
      (∀ v, Twenty.Choice (run (put (run z (d+20*k+stage i)) v) (8-stage i)) v) := by
  obtain ⟨i,v⟩ := a.instructions k
  exact ⟨i,fun t l j => by rw [run_add _ (d+20*k)];exact v.only t l j,
    by rw [run_add _ (d+20*k)];exact v.actual,fun w => by rw [run_add _ (d+20*k)];exact v.edit w⟩

theorem Programmed.first_gate (a : Programmed z d r) :
    (token false).fires (run z (extraTime d r)) ∧ Gate (run z (extraTime d r-1)) := by
  refine ⟨(a.first _ (by unfold extraTime;split <;>omega)).mpr rfl,?_⟩
  cases r
  · obtain ⟨i,v⟩ := a.instructions 1
    rw [show extraTime d false-1=d+20*1+8 by unfold extraTime;simp,run_add]
    exact v.path.gate a.pair.2
  obtain ⟨i,v⟩ := a.instructions 0
  rw [show extraTime d true-1=d+20*0+8 by unfold extraTime;simp,run_add]
  exact v.path.gate a.pair.1

variable (n : Nat) (g : Fin 16) (a b : Bool)

theorem programmed (u : Nat) : Programmed (initial n g a b u) (date n) (Program.value g a b) :=
  ⟨quiet n g a b _,live _ _ _ _ _,answers _ _ _ _ _⟩

theorem computes (w : List Bool) :
    Programmed ((code n g).row (a::b::w)) (4260+70*n) (Program.value g a b) := by
  rw [encoded,show 4260+70*n=date n by unfold date Jump.time;omega]
  exact programmed _ _ _ _ _

end Rule30.Quick.Seven.Repeater
