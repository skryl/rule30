import Rule30.CompassBellApertureSevenSoundPortRivetClock
import Rule30.CompassBellApertureSevenSoundPortRivetTable

/-! Both operands are present literally, with the western bit
complemented. The local rule computes equality, and 0010 tests
its negation without a counter or a second clock input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet

structure Pins (x : Row) (a b : Bool) : Prop where
  west : x (-1)=(!b)
  center : x 0=false
  east : x 1=a

structure Verdict (x : Row) (a b : Bool) : Prop where
  on : gate x=true
  bit : x 0=(!(a ^^ b))
  alarm : Sound.alarmBit.fires x ↔ a≠b

variable {p : Feed} {x : Row} {a b : Bool}

theorem Verdict.good (h : Verdict x a b) (g : a=b) :
    tick x=true ∧ missing x=false ∧ ¬Sound.alarmBit.fires x := by
  simp [tick,missing,h.on,h.bit,h.alarm,g]

theorem Verdict.bad (h : Verdict x a b) (g : a≠b) :
    x 0=false ∧ tick x=false ∧ missing x=true ∧ Sound.alarmBit.fires x := by
  have u : (!(a ^^ b))=false := by cases a <;> cases b <;> simp_all
  simp [tick,missing,h.on,h.bit,h.alarm,g,u]

theorem pins (h : Aligned x (wave p) 24) (e : x 1=a) : Pins x a (p 0).2 := by
  refine ⟨?_,?_,e⟩
  · rw [h.pin,localCard _ (by decide),localCard _ (by decide)]
    cases (p 0).1 <;> cases (p 0).2 <;> decide
  rw [h.mid,localCard _ (by decide)]
  cases (p 0).1 <;> rfl

theorem verdict (h : Aligned x (wave p) 24) (e : x 1=a) :
    Verdict (Rule30.step x) a (p 0).2 := by
  have v := pins h e
  have mid : Rule30.step x 0=(!(a ^^ (p 0).2)) := by
    change localRule (x (-1)) (x 0) (x 1)=_
    rw [v.west,v.center,v.east]
    cases a <;> cases (p 0).2 <;> decide
  have w (j : Nat) : rim (Rule30.step x) (j+1)=line p 25 (j+1) := h.left j
  have pat := patternAt p (t:=25) (by decide)
  have f : gate (Rule30.step x)=true := by
    change pulse (rim (Rule30.step x))=true
    rw [pulse,w 0,w 1,w 2,w 3,w 4,w 5,w 6]
    exact pat.1
  refine ⟨f,mid,?_⟩
  rw [Sound.alarmBit_iff]
  have r := pat.2.2.2 rfl
  change (rim (Rule30.step x) 3,rim (Rule30.step x) 2,rim (Rule30.step x) 1,
    Rule30.step x 0)=(false,false,true,false) ↔ _
  rw [w 2,w 1,w 0,mid]
  rw [Prod.mk.injEq,Prod.mk.injEq] at r
  rw [r.1,r.2.1,r.2.2]
  cases a <;> cases (p 0).2 <;> decide

theorem probe (h : Stage x p) :
    Pins (run x 24) (p 0).1 (p 0).2 ∧ Verdict (run x 25) (p 0).1 (p 0).2 := by
  obtain ⟨v,z,g,c⟩ := tested h (t:=24) (by decide)
  have tab : ∀a : Bool, ∀z∈levels a 24,z.testBit 0=a := by decide +kernel
  have r : run x 24 1=(p 0).1 := (c 0 (by decide)).symm.trans (tab _ _ g)
  exact ⟨pins v r,verdict v r⟩

theorem silent (h : Stage x p) {t : Nat} (l : t<25) : Regular (run x t) t :=
  regular (tested h (by omega : t≤24)).1 (by omega)

theorem matching (h : Stage x p) (g : (p 0).1=(p 0).2) {t : Nat} (l : t<26) :
    Regular (run x t) t := by
  by_cases m : t<25
  · exact silent h m
  rw [show t=25 by omega]
  have z := (probe h).2
  exact ⟨z.on,(z.good g).1,(z.good g).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
