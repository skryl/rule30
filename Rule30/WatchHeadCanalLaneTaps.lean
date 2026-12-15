import Rule30.WatchHeadCanalLaneClock

/-! Every positive command uses an actual moving tap with positive
polarity. This includes both the first generated symbol and its child.
The remote input cell and the original head are distinct. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Fast (Clock)

variable (m n : Nat)
def live (m n : Nat) := sender m n true

private theorem pin {j k z : Nat} (p : High ((live m n).row (2^j)) (root m n) 0 z)
    (l : k<21) (a : z.testBit k≠seed.testBit k)
    (g : ∀ i : Fin 21, k<i.val → z.testBit i.val=seed.testBit i.val) :
    (live m n).tap j=root m n+↑k := by
  apply ((live m n).change j).unique
  have h : High (live m n).x (root m n) 0 seed := seedHigh m n
  constructor
  · rw [p,h,body,body,if_pos l,if_pos l]
    exact a
  intro r u
  obtain ⟨i,rfl⟩ : ∃ i : Nat, r=root m n+↑i := ⟨(r-root m n).toNat,by omega⟩
  rw [p,h,body,body]
  by_cases b : i<21
  · rw [if_pos b,if_pos b];exact g ⟨i,b⟩ (by dsimp;omega)
  rw [if_neg b,if_neg b]

theorem pins :
    (live m n).tap 1=root m n+17 ∧ (live m n).tap 4=root m n+12 ∧
    (live m n).tap 7=root m n+7 ∧ (live m n).tap 10=root m n := by
  have u := seedHigh m n
  refine ⟨pin (k:=17) m n (u.sample m 2 0 (by decide) (by decide) points.2.1) ?_ ?_ ?_,
    pin (k:=12) m n (u.sample m 16 0 (by decide) (by decide) points.2.2.1) ?_ ?_ ?_,
    pin (k:=7) m n (u.sample m 128 0 (by decide) (by decide) points.2.2.2.1) ?_ ?_ ?_,?_⟩
  all_goals first | decide +kernel | skip
  have z := pin (j:=10) (k:=0) m n (u.sample m 1024 0 (by decide) (by decide) points.2.2.2.2.1)
    (by decide) (by decide +kernel) (by decide +kernel)
  simpa using z

theorem data :
    (live m n).row 0 ((live m n).tap 1)=true ∧
    (live m n).row 385 ((live m n).tap 4)=false ∧
    (live m n).row 409 ((live m n).tap 7)=true ∧
    (live m n).row 3545 ((live m n).tap 10)=true := by
  obtain ⟨a,b,c,d⟩ := pins m n
  have h := seedHigh m n
  have e : High ((live m n).row 0) (root m n) 0 seed := by rw [Clock.zero];exact h
  have f : High ((live m n).row 385) (root m n) 0 0xc399 :=
    h.sample m 385 0 (by decide) (by decide) points.2.2.2.2.2.1
  have g : High ((live m n).row 409) (root m n) 0 0x9991 :=
    h.sample m 409 0 (by decide) (by decide) points.2.2.2.2.2.2.1
  have u : High ((live m n).row 3545) (root m n) 0 0x9a23 :=
    h.sample m 3545 1 (by decide) (by decide) points.2.2.2.2.2.2.2.2.1
  have j := u 0
  rw [Int.natCast_zero,Int.add_zero] at j
  rw [a,b,c,d]
  exact ⟨(e 17).trans (by decide +kernel),(f 12).trans (by decide +kernel),
    (g 7).trans (by decide +kernel),j.trans (by decide +kernel)⟩

theorem distinct : (live m n).tap 1<bit m n ∧
    board m n false ((live m n).tap 1)=board m n true ((live m n).tap 1) := by
  have h := enough m
  have v : (live m n).tap 1<bit m n := by rw [(pins m n).1,bit,input];omega
  exact ⟨v,(pinned m n _ (by omega)).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
