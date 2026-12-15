import Rule30.DoubleTapePentBeatRun

/-! A one-site vertical test for both versions of the two-counter
compiler. Dates are the start of a word, known ten ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Rule30.Two
open Reach.First.Flow (Stages answers)
open Reach.First.Global (stages epoch)
open Barrington.Uniform (values)
open Ray (Table)
set_option Elab.async false

variable {α : Type} {f : Stages α} {v : α → Bool} {a : Nat → Bool}
variable {p : Stream} {m : Nat}

theorem binary (f : Stages α) (v : α → Bool) : Binary (Tempo.plan f v) :=
  fun i => ⟨Flow.marked f (i+1),Barrington.read v (Flow.pin f i),rfl⟩

private theorem at_hit (p : Stream) (i : Nat) (e : (p i).device.cost=10) :
    Stream.clock p i+1250=Tempo.stamp p i+132 := by
  rw [Tempo.stamp,e,Flash.elapsed]

theorem spatial (h : Binary p) (s : State) (t : Nat) :
    alarm (Stream.input p s) t ↔
      ∃ u,t=u+132 ∧ (Flash.alarm 10 0).fires (run (Stream.input p s) u) := by
  simp only [alarm,live h,Tempo.live h.mixed (show 10≤40 by decide),Hit,
    Bool.toNat_false,Nat.add_zero]
  constructor
  · rintro ⟨i,e,rfl,w⟩
    exact ⟨_,at_hit p i e,i,e,rfl,w⟩
  rintro ⟨u,rfl,i,e,rfl,w⟩
  exact ⟨i,e,(at_hit p i e).symm,w⟩

theorem finite_spatial (h : Binary p) (n : Nat) (s : State) (t : Nat) :
    alarm (Flash.input p n s) t ↔
      ∃ u,t=u+132 ∧ (Flash.alarm 10 0).fires (run (Flash.input p n s) u) := by
  simp only [alarm,report h,Tempo.report h.mixed (show 10≤40 by decide),Hit,
    Bool.toNat_false,Nat.add_zero]
  constructor
  · rintro ⟨i,l,e,rfl,w⟩
    exact ⟨_,at_hit p i e,i,l,e,rfl,w⟩
  rintro ⟨u,rfl,i,l,e,rfl,w⟩
  exact ⟨i,l,e,(at_hit p i e).symm,w⟩

def date (f : Stages α) (h : Nat) := Tempo.date f h+132

theorem events (u : answers f v a) (b : Bool) (t : Nat) :
    alarm (Tempo.test f v b) t ↔ ∃ h,t=date f h ∧ a h=b := by
  rw [Tempo.test,spatial (binary _ _),←Tempo.test]
  simp only [Tempo.events u,date]
  constructor
  · rintro ⟨_,rfl,h,rfl,e⟩
    exact ⟨h,rfl,e⟩
  rintro ⟨h,rfl,e⟩
  exact ⟨_,rfl,h,rfl,e⟩

theorem finite_events (u : answers f v a) (b : Bool) (n t : Nat) :
    alarm (Tempo.finite f v b n) t ↔ ∃ h,h≤n ∧ t=date f h ∧ a h=b := by
  rw [Tempo.finite,finite_spatial (binary _ _),←Tempo.finite]
  simp only [Tempo.finite_events u,date]
  constructor
  · rintro ⟨_,rfl,h,l,rfl,e⟩
    exact ⟨h,l,rfl,e⟩
  rintro ⟨h,l,rfl,e⟩
  exact ⟨_,rfl,h,l,rfl,e⟩

theorem exact_time (p : Table m) (s : Ray.State m) (b : Bool) (t : Nat) :
    alarm (Tempo.machine p s b) t ↔
      ∃ d,t=date stages d ∧ (Universal.ready p s d ↔ b=true) := by
  rw [Tempo.machine,events (Reach.First.Global.answers p s)]
  apply exists_congr
  intro d
  rw [Bool.eq_iff_iff,Reach.First.Global.accepted_iff]
  rfl

theorem eventually (p : Table m) (s : Ray.State m) :
    Halts (Two.step p) (stopped p) s ↔ ∃ t,alarm (Tempo.machine p s true) t := by
  rw [Universal.halts]
  simp only [Universal.sample,exact_time]
  exact ⟨fun ⟨d,h⟩ => ⟨_,d,rfl,h⟩,fun ⟨_,d,_,h⟩ => ⟨d,h⟩⟩

theorem finite_exact (p : Table m) (s : Ray.State m) (h t : Nat) :
    alarm (Tempo.bounded p s h) t ↔
      ∃ d,d≤epoch m h ∧ t=date stages d ∧ Universal.ready p s d := by
  rw [Tempo.bounded,finite_events (Reach.First.Global.answers p s)]
  simp only [Reach.First.Global.accepted_iff,Universal.ready]

theorem finite_halts (p : Table m) (s : Ray.State m) (h : Nat) :
    (∃ t,alarm (Tempo.bounded p s h) t) ↔ Barrington.Machine.accepts p s h := by
  rw [←Universal.threshold]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨d,l,_,i,k,g⟩ := (finite_exact _ _ _ _).mp e
    exact ⟨i,by omega,g⟩
  intro e
  exact ⟨_,(finite_exact _ _ _ _).mpr ⟨_,Nat.le_refl _,rfl,e⟩⟩

theorem bound (d : Nat) :
    date stages d+10≤6201*(5+(d+1)*(d+1)+2*(d+1))+365*d+1260 := by
  have := Tempo.bound d
  unfold date;omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
