import Rule30.CompassBellApertureSevenSoundIntervalPair

/-! Apply the contact edit at the actual Queue head. A positive
loses the report and both single-site rhythms continue forever.
Editing a negative produces the double zero at every station. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open SparseTag

variable {x : Row} {t m : Nat} {b : Bool}

def QuietBoth (x : Row) (t : Nat) :=
  (∀i,run x i (-31)=pulse (t+i) ∧ run x i (-7)=Echo.pulse (t+i)) ∧
  ¬hears x ∧ ¬Echo.hears x ∧ ¬Two.alarm.eventually x ∧ ¬Echo.triple.eventually x

theorem muted (h : Shell.Input x (Shell.base t m) false) : QuietBoth x t := by
  have f (i : Nat) := Shell.phased (i:=i) h.1
    (fun j _ g => Canal.absent (Shell.off h) ⟨j,g⟩)
  have r (i : Nat) : run x i (-31)=pulse (t+i) := f i 31
  have s (i : Nat) : run x i (-7)=Echo.pulse (t+i) := Echo.normal (f i)
  have e : ¬Echo.hears x := by
    rintro ⟨i,g,u⟩
    have a : run x (i+1) (-7)=false := u
    rw [s] at g
    rw [s,←Nat.add_assoc,Echo.never _ g] at a
    contradiction
  refine ⟨fun i => ⟨r i,s i⟩,?_,e,?_,fun ⟨_,g⟩ => e ⟨_,Echo.double g⟩⟩
  · rintro ⟨i,g,u⟩
    have a : run x (i+1) (-31)=false := u
    rw [r] at g
    rw [r,←Nat.add_assoc,isolated _ g] at a
    contradiction
  rintro ⟨i,g⟩
  obtain ⟨a,c⟩ := (alarm_iff _).mp g
  have z : ∀k : Fin 13,Canal.ground k.val 32=false → pulse k.val=true := by decide +kernel
  have u := z ⟨(t+i)%13,by omega⟩
  simp only [Canal.ground,Canal.field,pulse,Nat.mod_mod] at u
  exact Bool.false_ne_true (c.symm.trans ((r i).trans (u (((f i) 32).symm.trans a))))

theorem induced (h : Shell.Input x (Shell.base t m) true) :
    let u := Shell.date t m-t
    Echo.triple.fires (run x (u+12)) ∧ Echo.low (run x (u+12)) ∧
    Two.alarm.fires (run x (u+98)) ∧ low (run x (u+97)) := by
  have g := (Shell.reaches h (Shell.distance t m)).2
  rw [show Shell.base t m-41*↑(Shell.distance t m)=0 by unfold Shell.base Canal.site;omega] at g
  have e := Canal.fires (Shell.reaches h (Shell.distance t m)).1
  have p := Echo.spatial g.1 e.1
  obtain ⟨q,a⟩ := passage g
  have z := q 98 (by omega)
  rw [←run_add] at p z a
  rw [show Shell.date t m-t=57+129*Shell.distance t m+1 by unfold Shell.date Shell.distance;omega]
  exact ⟨p,Echo.double p,a,z,((alarm_iff _).mp a).2⟩

theorem switched (h : Shell.Input x (Shell.base t m) (!b)) :
    (Two.alarm.eventually x ↔ b=false) ∧ (hears x ↔ b=false) ∧
    (Echo.hears x ↔ b=false) ∧ (b=true → QuietBoth x t) := by
  cases b
  · obtain ⟨_,g,u,v⟩ := induced h
    exact ⟨iff_of_true ⟨_,u⟩ rfl,iff_of_true ⟨_,v⟩ rfl,iff_of_true ⟨_,g⟩ rfl,by simp⟩
  have z := muted h
  exact ⟨iff_of_false z.2.2.2.1 (by decide),iff_of_false z.2.1 (by decide),
    iff_of_false z.2.2.1 (by decide),fun _ => z⟩

theorem reversal (q : Envelope.Pair) (b : Bool) (j : Nat) :
    let y := view (q.edit b) j
    (Two.alarm.eventually y ↔ b=false) ∧ (hears y ↔ b=false) ∧
    (Echo.hears y ↔ b=false) ∧ (b=true → QuietBoth y q.time) :=
  switched (q.switched b j)

theorem beforeExtension (xs : Bits) (n : Nat) (b : Bool) (j : Nat) :
    let y := view (Current.edited xs n b) j
    (Two.alarm.eventually y ↔ b=false) ∧ (hears y ↔ b=false) ∧
    (Echo.hears y ↔ b=false) ∧ (b=true → QuietBoth y (Tide.time xs n)) :=
  switched (Current.switched xs n b j)

end Rule30.Watched.Control.Seven.Edge.Sound.Two
