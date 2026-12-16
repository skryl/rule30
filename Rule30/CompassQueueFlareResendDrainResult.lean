import Rule30.CompassQueueFlareResendDrainDelay

/-! A physical clock break is equivalent to queue exhaustion for
the two input words. No observation of the source run controls
the alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

open Train (packet)

def ends (b : Bool) := Halts CTS.next halted (CTS.initial program (input b))

theorem classification (b : Bool) : ends b ↔ b=false := by
  cases b
  · exact iff_of_true ⟨4,rfl⟩ rfl
  exact iff_of_false (by rintro ⟨i,h⟩;exact ongoing _ h) (by decide)

theorem intrinsic (n : Nat) (b : Bool) :
    let x := (code n).row (input b)
    (ends b ↔ Column.detects x) ∧
    (ends b ↔ ∃ t,packet (run x t) (site n)) ∧
    (ends b ↔ Prefix.alarm.eventually x) ∧
    (¬ends b ↔ Column.Heartbeat.intact x) := by
  dsimp only
  rw [placed,Column.equivalence (ready n b),Prefix.hears,classification,
    Column.Heartbeat.exact_clock (ready n b)]
  cases b
  · have v := (flight n).2.2.1.rings
    have w : ∃ t,packet (run (board n false) t) (site n) := ⟨226,(retry n).1⟩
    simp only [v,w,iff_self,not_true_eq_false,and_self]
  have v := silent n
  have w : ¬∃ t,packet (run (board n true) t) (site n) := by rintro ⟨t,p⟩;exact absent n t p
  simp only [v,w,Bool.true_eq_false,iff_self,not_false_eq_true,and_self]

theorem ordinary (n : Nat) (b : Bool) :
    let q := clock n b
    (∀ k,active b k →
      parse q 3 (q.row (time b k)) k (source b k).tape=true ∧
      ∃ t,0<t ∧ (∀ d,Move q [2,1] (q.row (time b k)) d ↔ d=t) ∧
        time b k+t=time b (k+1)) ∧
    (ends b →
      (∀ k,halted (source b k) ↔ 4≤k) ∧
      time b 4=57 ∧ parse q 3 (q.row 57) 4 []=true ∧
      (∀ t,¬Move q [2,1] (q.row 57) t) ∧
      (∀ i≤57,¬packet (run q.x i) (site n)) ∧
      packet (run q.x 226) (site n) ∧
      ¬Port.pulse (run q.x 227) (site n) ∧
      packet (run q.x 272) (site n) ∧
      Port.firstPulse q.x (site n) 273 ∧
      Column.initialPair q.x (302+26*n)) ∧
    (¬ends b →
      (∀ i,¬halted (source b i)) ∧
      (∀ i,¬packet (run q.x i) (site n)) ∧
      Column.Heartbeat.intact q.x) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k l
    obtain ⟨_,a,t,p,q,d,_⟩ := moves n b k l
    exact ⟨a,t,p,q,d⟩
  · intro h
    have e := (classification b).mp h
    subst b
    obtain ⟨u,v,w,g,_⟩ := retry n
    have z := (disabled n).2
    refine ⟨empty,rfl,(z.1 4 []).mpr ⟨rfl,rfl⟩,z.2,?_,u,v,w,g,pair n⟩
    intro i hi p
    have d := (packets n (t:=i) (by omega)).mp p
    omega
  intro h
  cases b
  · exact False.elim (h ((classification _).mpr rfl))
  exact ⟨ongoing,absent n,(Column.Heartbeat.exact_clock (ready n true)).mpr (silent n)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
