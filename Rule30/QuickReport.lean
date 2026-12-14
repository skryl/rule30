import Rule30.QuickLog
import Rule30.QuickCutoffCone

/-!
Read the log with two physical detectors. No observations outside
the selected round range are possible on the capped orbit.
-/
namespace Rule30.Quick.Label

open Return (Safe start resume)
open Return.Cutoff (capped)

variable {x n i z : Nat}

theorem locate (r : Safe x) (n t : Nat) (b : Bool) :
    (pattern b).fires (run (capped (8*n) x) t) ↔
      ∃ j y, (j,y) ∈ log x n ∧ t=tick j ∧ y.testBit 3=b := by
  rw [Return.Cutoff.output r]
  constructor
  · rintro ⟨l,h,v⟩
    by_cases u : t<4
    · rw [r.run_half (by omega),off _ _ (by omega) (by omega)] at h
      contradiction
    obtain ⟨j,d,w,rfl⟩ : ∃ j d, d<8 ∧ t=4+(8*j+d) :=
      ⟨(t-4)/8,(t-4)%8,by omega,by omega⟩
    have e := r.2.phase j d (by omega)
    rw [run_add,r.entry.1,e] at h
    have k : d=0 := by
      by_cases a : d=0
      · exact a
      rw [off _ _ (by omega) w] at h;contradiction
    subst d
    rw [Nat.add_zero,Return.Cutoff.cycle r] at v
    refine ⟨j,word (resume x) j,member.mpr ⟨by omega,rfl,?_⟩,rfl,v⟩
    rw [←mark];exact h
  rintro ⟨j,y,a,rfl,v⟩
  obtain ⟨l,rfl,h⟩ := member.mp a
  rw [tick,Return.Cutoff.cycle r,mark]
  exact ⟨by omega,h,v⟩

def Receipt (u : Row) (t : Nat) (b : Bool) :=
  run u t 4=b ∧ run u (t+4) 2=b ∧ run u (t+8) 1=b ∧ run u (t+8) 2=b

theorem receipt (r : Safe x) (e : (i,z)∈log x n) :
    Receipt (capped (8*n) x) (tick i) (z.testBit 3) := by
  obtain ⟨l,rfl,h⟩ := member.mp e
  have a := r.2.stable i
  have f := a.sends (port a h)
  unfold Receipt tick
  rw [Return.Cutoff.keep_four r _ _ (by omega) _ (by decide),
    Return.Cutoff.keep_four r _ _ (by omega) _ (by decide),
    Return.Cutoff.keep_four r _ _ (by omega) _ (by decide),
    Return.Cutoff.keep_four r _ _ (by omega) _ (by decide),
    run_add _ (4+8*i) 4,run_add _ (4+8*i) 8,Return.Cutoff.cycle r]
  exact ⟨rfl,f.1,f.2.2.1,f.2.2.2.1⟩

def Sole (u : Row) (t : Nat) (b : Bool) :=
  Receipt u t b ∧ ∀ s c, (pattern c).fires (run u s) ↔ s=t ∧ b=c

theorem only_one (r : Safe x) {b : Bool} (h : single (log x n) b=true) :
    ∃ i<n, Sole (capped (8*n) x) (tick i) b := by
  obtain ⟨i,z,e,rfl⟩ := one h
  have f : (i,z)∈log x n := by rw [e];simp
  refine ⟨i,(member.mp f).1,receipt r f,?_⟩
  intro s c
  rw [locate r,e]
  simp only [List.mem_singleton]
  constructor
  · rintro ⟨j,y,p,h⟩
    cases p;exact h
  intro h;exact ⟨i,z,rfl,h⟩

theorem leading (r : Safe x) {ys : List Entry} (e : log x n=(i,z)::ys)
    (t : Nat) (l : t<tick i+4) (c : Bool) :
    (pattern c).fires (run (capped (8*n) x) t) ↔ t=tick i ∧ z.testBit 3=c := by
  rw [locate r]
  constructor
  · rintro ⟨j,y,f,rfl,v⟩
    have a : i≤j := by
      by_cases b : i≤j
      · exact b
      have bad := (head e).2.2.2 j (by omega)
      rw [←(member.mp f).2.1,(member.mp f).2.2] at bad
      contradiction
    have k : j=i := by unfold tick at l;omega
    subst j
    have m := (member.mp f).2.1
    rw [m,←(head e).2.1] at v
    exact ⟨rfl,v⟩
  rintro ⟨rfl,w⟩
  exact ⟨i,z,by rw [e];simp,rfl,w⟩

end Rule30.Quick.Label
