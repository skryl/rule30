import Rule30.QuickStopFreeSpanHistory
import Rule30.QuickStopFreeWave

/-! An infinite backward orbit in one cylinder, with a single exit at the next step. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

theorem return_iff (a : Primed x) : Primed (run x 11) ↔ delay x=0 := by
  refine ⟨?_,a.reset⟩
  intro v
  have r := a.stages (t:=11) (by unfold duration;omega)
  have u := v.2
  rcases cases_delay x with d|d|d
  · exact d
  · have c : ∀j : Fin (stage 2 11).size,(stage 2 11).get j.val≠0x14b51d := by decide +kernel
    rw [d] at r
    obtain ⟨i,q⟩ := r.2
    change low (move (run x 11))%2^21=_ at q
    exact False.elim (c i (q.symm.trans u))
  have c : ∀j : Fin (stage 3 11).size,(stage 3 11).get j.val%2^21≠0x14b51d := by decide +kernel
  rw [d] at r
  obtain ⟨i,q⟩ := r.2
  change low (move (run x 11))%2^22=_ at q
  apply False.elim
  apply c i
  rw [←q,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 21≤22)),u]

def Exit (f : Nat → Row) :=
  (∀k,Primed (f k)) ∧ (∀k,run (f (k+1)) 11=f k) ∧ ¬Primed (run (f 0) 11)


variable {f : Nat → Row}

theorem Exit.history (h : Exit f) : History f := by
  have zero (k : Nat) : delay (f (k+1))=0 :=
    (return_iff (h.1 _)).mp ((h.2.1 k).symm ▸ h.1 k)
  refine ⟨h.1,?_,fun k => ⟨zero k,h.2.1 k⟩⟩
  have v := (Map.later (h.1 1) (k:=1) (by
    intro i l
    rw [show i=0 by omega]
    exact decide_eq_false (fun b => b (zero 0))) (by decide)).2
  have u : delay (f 0)≠0 := fun g => h.2.2 ((h.1 0).reset g)
  have e : choice (f 1) 1=delay (f 0) := by rw [choice,Nat.mul_one,h.2.1 0]
  split at v <;> omega

theorem exit_iff : Unlimited ↔ ∃f,Exit f := by
  rw [history_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h.1,fun k => (h.2.2 k).2,fun a => by
      have g := (return_iff (h.1 0)).mp a
      rw [h.2.1] at g
      contradiction⟩
  exact fun ⟨_,h⟩ => ⟨_,h.history⟩


theorem History.three (h : History f) (k : Nat) :
    (Map.Wave.cold (operand (f k))=true ∧ delay (f k)=0) ∨
    ((operand (f k)=39 ∨ operand (f k)=125) ∧ delay (f k)=2) := by
  have e := (h.fast (k+3)).2.1.2
  have c := Map.Wave.classify (k:=3) (h.1 (k+3))
    (fun i l => e _ (by omega)) (by decide)
  simp only [Map.Wave.value,choice,h.move] at c
  exact c.imp id (fun a => ⟨a.1,a.2.1⟩)

theorem Exit.trials (a : Exit f) :
    (operand (f 0)=39 ∨ operand (f 0)=125) ∧
    ∀k,Map.Wave.cold (operand (f (k+1)))=true := by
  have h := a.history
  constructor
  · rcases h.three 0 with ⟨_,p⟩ | ⟨p,_⟩
    · rw [h.2.1] at p;contradiction
    exact p
  intro k
  rcases h.three (k+1) with ⟨p,_⟩ | ⟨_,p⟩
  · exact p
  rw [(h.2.2 k).1] at p;contradiction

end Rule30.Quick.Stop.Free.Port.Span
