import Rule30.WatchHeadCanalMeterThirteenTwoMark

/-! Ordinary and diagnostic outcomes for every eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two

variable {x : Row} {p : Data}

theorem Start.assigned (a : Start x p) (q r : Data) :
    let y := path x q r
    input (y 0)=p ∧ Two.first (y 1)=q ∧ written (y 2)=r ∧
      Two.mark (y 8)=positive r ∧
      ((∃t,alarm y t) ↔ positive r=true) ∧
      ((∃t,Meter.alarm y t) ↔ positive r=true) := by
  refine ⟨a.received,(a.first q).first,(a.rewrite q r).written,a.mark q r,?_⟩
  cases h : positive r with
  | false =>
    exact ⟨iff_of_false (fun ⟨i,e⟩ => (a.silent q r h i).1 e) (by decide),
      iff_of_false (fun ⟨i,e⟩ => (a.silent q r h i).2 e) (by decide)⟩
  | true =>
    have g : r=(true,true) := by
      rcases r with ⟨b,c⟩
      cases b <;> cases c <;> first | rfl | contradiction
    subst r
    have w := (a.lit q).2.2
    exact ⟨iff_of_true ⟨_,w.2.1.1⟩ rfl,iff_of_true ⟨_,w.2.2.2.1⟩ rfl⟩

theorem Start.recorded (a : Start x p) : Recorded (run x) p := by
  obtain ⟨b,c,d,e,_⟩ := a.assigned p p
  rw [←a.genuine]
  exact Two.recorded p b c d e

theorem Start.released (a : Start x p) (e : marked p) : Released x 1 := by
  have h := (tag p).mp e
  have q : p=(true,true) := by
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> first | rfl | contradiction
  subst p
  have g := (a.lit (true,true)).1
  rw [a.genuine] at g
  obtain ⟨j,v,r⟩ := a.accepted.released (t:=13) g
  rwa [show 1=j by omega]

theorem Start.active (a : Start x p) (e : ¬marked p) : Active x := by
  have h := Bool.eq_false_iff.mpr (fun g => e ((tag p).mpr g))
  apply a.accepted.active
  intro k u
  obtain ⟨i,v⟩ := a.accepted.verdict.1.mpr ⟨_,u⟩
  rw [←a.genuine] at v
  exact a.dark p p h i v

theorem Start.result (a : Start x p) :
    Recorded (run x) p ∧
    ((∃t,alarm (run x) t) ↔ marked p) ∧
    ((∃t,Meter.alarm (run x) t) ↔ marked p) ∧
    (marked p → Released x 1) ∧ (¬marked p → Active x) := by
  have v := (a.assigned p p).2.2.2.2
  rw [a.genuine,←tag] at v
  exact ⟨a.recorded,v.1,v.2,a.released,a.active⟩

theorem result (p : Data) :
    Recorded (run (source p)) p ∧
    ((∃t,alarm (run (source p)) t) ↔ marked p) ∧
    ((∃t,Meter.alarm (run (source p)) t) ↔ marked p) ∧
    (marked p → Released (source p) 1) ∧ (¬marked p → Active (source p)) :=
  (mounted p).result

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
