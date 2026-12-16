import Rule30.WatchHeadCanalMeterVoteClock
import Rule30.WatchHeadCanalMeterNoise

/-! The majority control and clock receiver tolerate time-dependent
eastern interference. Only the next cells inside a stated boundary
need to follow the rule, even with a different exterior every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
open Packet

def Feed (y : Nat → Row) := ∀ t<52, Clean y t (62-↑t)

variable {y : Nat → Row} {a b c : Bool} {t : Nat}

theorem Feed.cone (f : Feed y) (l : t≤52) (j : Int) (q : j+↑t≤63) :
    y t j=run (y 0) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [f t l j (by omega),run]
    unfold Rule30.step
    rw [ih (by omega) _ (by omega),ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem Feed.frame (f : Feed y) (h : Data (y 0) a b c) (l : t≤52) : Intact y t :=
  Lower.copy (h.frame l).1 (fun j v => f.cone l j (by omega))

theorem Feed.prior (f : Feed y) (h : Data (y 0) a b c) (i : Nat) (l : i<2) :
    operand (y (26*i))=true :=
  (f.cone (t:=26*i) (by omega) 5 (by omega)).trans (h.prior i l)

theorem Feed.arrival (f : Feed y) (h : Data (y 0) a b c) (e : code a b c=true) :
    Arrival (y 52) := by
  refine ⟨(f.frame h (by decide : 52≤52)).phase (by decide),fun i l => ?_⟩
  rw [f.cone (t:=52) (by decide) _ (by omega)]
  exact (h.arrival e).2 i l


theorem Feed.releases (f : Feed y) (h : Data (y 0) a b c) (e : code a b c=true)
    (p : ∀i<19,Clean y (52+i) 6) (q : ∀i<54,Clean y (71+i) (-2)) : Released y 2 :=
  noisyEdges (Meter.waiting (fun _ l => f.frame h l) (f.prior h)) (f.arrival h e).ready.low p q

theorem Feed.locks (f : Feed y) (h : Data (y 0) a b c) (e : code a b c=false)
    (p : ∀k,Clean y (52+k) 11) (k : Nat) : Locked (y (52+k)) 0 (12+(52+k)) := by
  have q := holdLock (z:=y 52) (h.locks (k:=0) e)
    (fun j l => f.cone (by decide : 52≤52) j (by omega))
  rw [←Nat.add_assoc]
  exact lockedForever q p k

theorem Feed.live (f : Feed y) (h : Data (y 0) a b c) (e : code a b c=false)
    (p : ∀k,Clean y (52+k) 11) : Active y := by
  apply active
  · intro i
    by_cases l : i<52
    · exact f.frame h (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    exact (f.locks h e p k).1
  intro j
  by_cases l : j<2
  · exact f.prior h j l
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 52≤26*j by omega)
  obtain ⟨_,z,v,m⟩ := f.locks h e p k
  rw [←r,show (12+26*j)%13=12 by omega] at v
  have u : ∀z∈safe 12,z.testBit 4=true := by decide +kernel
  rw [r]
  exact (m 4 (by decide)).symm.trans (u z v)


/-- One common bound suffices without knowing whether a packet
will be sent. The active and released cases above allow sharper ones. -/
theorem Feed.result (f : Feed y) (h : Data (y 0) a b c)
    (p : ∀k,Clean y (52+k) 11) :
    if code a b c then Released y 2 else Active y := by
  cases e : code a b c
  · exact f.live h e p
  refine f.releases h e (fun i _ j v => p i j (by omega)) ?_
  intro i _ j v
  rw [show 71+i=52+(19+i) by omega]
  exact p _ j (by omega)

theorem Data.live {x : Row} (h : Data x a b c) (e : code a b c=false) : Active (run x) :=
  Feed.live (fun _ _ _ _ => rfl) h e (fun _ _ _ => rfl)


theorem Data.alarm {x : Row} (h : Data x a b c) :
    (∃i,Meter.alarm (run x) i) ↔ code a b c=true := by
  constructor
  · rintro ⟨i,v⟩
    cases e : code a b c with
    | true => rfl
    | false => exact False.elim ((h.live e).2.2 i v)
  intro e
  exact ⟨125,(h.releases e).2.2.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
