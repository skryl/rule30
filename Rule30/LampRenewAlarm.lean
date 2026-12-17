import Rule30.LampRenewWrite

/-!
A fixed Boolean test of twelve cells on one row identifies exactly
the launches of transfers of one that overwrite their own source.
The test has no clock argument or temporal state.
-/
namespace Rule30.Quick.LampRenew

open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def sample (u : Row) : Nat := pack (fun i => u (1+↑i)) 12

def alarm (u : Row) : Prop := LampNand.lit.fires u ∧ changes (sample u)=true

/-- A predicate may compute an arbitrary function of the listed cells. -/
def Reads (s : List Int) (f : Row → Prop) :=
  ∀ u v, (∀ i∈s, u i=v i) → (f u ↔ f v)

def sites : List Int := [1,2,3,4,5,6,7,8,9,10,11,12]

theorem localAlarm : Reads sites alarm := by
  intro u v h
  have a : sample u=sample v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [sample,sample,pack_bit,pack_bit]
    by_cases l : i<12
    · rw [h (1+↑i) (by simp [sites];omega)]
    simp [l]
  rw [alarm,alarm,a,LampNand.lit_iff,LampNand.lit_iff,h 1 (by decide),h 2 (by decide),
      h 3 (by decide),h 4 (by decide)]

variable {x : Nat}

theorem starts (h : Ready x) : alarm (row x) ↔ changes x=true := by
  have a : Agree (sample (row x)) x 12 := by
    intro i hi
    rw [sample,pack_bit,decide_eq_true hi,Bool.true_and,row,right]
  rw [alarm,LampNand.one_iff h,enough a]
  exact and_iff_right_of_imp (fun p => ((Bool.and_eq_true _ _).mp p).1)

theorem reports (h : Ready x) (t : Nat) :
    alarm (run (row x) t) ↔ ∃ i, t=8*i ∧ changes (word x i)=true := by
  constructor
  · intro f
    obtain ⟨i,e,_⟩ := (LampNand.reports h true t).mp f.1
    change t=8*i at e
    refine ⟨i,e,(starts (h.stable i)).mp ?_⟩
    rw [←h.round,←e]
    exact f
  rintro ⟨i,rfl,e⟩
  rw [h.round]
  exact (starts (h.stable i)).mpr e

theorem sound (h : Ready x) {t : Nat} (e : alarm (run (row x) t)) :
    Overwrite (run (row x) t) := by
  obtain ⟨i,rfl,d⟩ := (reports h t).mp e
  rw [h.round]
  exact overwrite (h.stable i) d

/-- A fresh listener can begin at any ordinary tick. -/
theorem window (h : Ready x) (t : Nat) :
    ∃ r, t≤r ∧ r<t+1216 ∧ alarm (run (row x) r) ∧ Overwrite (run (row x) r) := by
  obtain ⟨i,l,p,e⟩ := recurring h ((t+7)/8)
  have f := (reports h (8*i)).mpr ⟨i,rfl,e⟩
  exact ⟨8*i,by omega,by omega,f,sound h f⟩

/-- The minimality question already makes sense on the smaller class
of words starting with two high copies. -/
def Exact (f : Row → Prop) :=
  ∀ x, Pace.Active x → ∀ t, f (run (row x) t) ↔ ∃ i, t=8*i ∧ changes (word x i)=true

theorem exactAlarm : Exact alarm := fun _ a => reports a.1

end Rule30.Quick.LampRenew
