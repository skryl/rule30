import Rule30.WatchHeadCanalDirect

/-! Both positive decisions require the live tap. A one-cell
edit at the later negative configuration cannot create a signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct

def point (q : Kind) (n : Nat) := site (n+size q)+31
def index (q : Kind) := 41*(size q-stop q)+30
def deadline (q : Kind) (n : Nat) := time q+(55+129*(n+size q))

variable (q : Kind) (n : Nat)

private theorem highWord : high q%2^36=Latch.key true := by cases q <;> decide +kernel

theorem active :
    Latch.Input (run (board q n true) (time q)) (site (n+size q)) true := by
  rw [pulse]
  refine ⟨lower _ _ _,?_⟩
  intro i hi
  rw [upper,←highWord q,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem first : Watched.Control.First (board q n true) (deadline q n) := by
  have r := fires (Latch.report (active q n) (n+size q)).1
  refine ⟨by rw [deadline,run_add];exact r.1,?_⟩
  intro i l
  by_cases g : i<time q
  · exact dark q n true i g
  rw [show i=time q+(i-time q) by omega,run_add]
  exact r.2 _ (by unfold deadline at l;omega)

private theorem locked :
    inspect sleeps (rate q) (phase q) (low q)=true ∧
    inspect sleeps (rate q) (phase q) (low q ^^^ 2^(index q))=true :=
  by cases q <;> decide +kernel

theorem never : ¬Watched.alarm.eventually (board q n false) := by
  rintro ⟨i,e⟩
  by_cases g : i<time q
  · exact dark q n false i g e
  rw [show i=time q+(i-time q) by omega,run_add,lock] at e
  exact absent (silent (locked q).1 _) ⟨_,e⟩

theorem decision (b : Bool) : Watched.alarm.eventually (board q n b) ↔ b=true := by
  cases b
  · exact iff_of_false (never q n) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨_,(first q n).1⟩⟩

theorem contact : point q n=site n+↑(tap q)+↑(time q) := by
  cases q <;> unfold point site size tap time <;> simp <;> omega

theorem edit (b v : Bool) :
    Watched.alarm.eventually (trial (run (board q n b) (time q)) (point q n) v) ↔
      b=true ∧ v=true := by
  cases b
  · rw [lock]
    apply iff_of_false _ (by simp)
    let x := lay (site (n+stop q)) (phase q) (low q)
    by_cases h : v=x (point q n)
    · rw [h,show x=lay _ _ _ from rfl,identity]
      exact absent (silent (locked q).1 _)
    have f := Bool.eq_not_of_ne h
    have s : point q n=site (n+stop q)+1+↑(index q) := by
      have r : stop q≤size q := by cases q <;> decide
      unfold point site index
      omega
    rw [f]
    change ¬Watched.alarm.eventually (flip (lay _ _ _) _)
    rw [s,complement]
    exact absent (silent (locked q).2 _)
  simp only [true_and]
  exact Latch.verdict (Latch.change (active q n) v)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
