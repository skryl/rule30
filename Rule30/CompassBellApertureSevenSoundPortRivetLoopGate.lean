import Rule30.CompassBellApertureSevenSoundPortRivetLoop

/-! The high comparator has a three-cell alarm to its east.
A single incoming difference can trigger it. No constraint on
the western wake is needed, even during the final approach. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

def alarm : Detector := ⟨0,[false,true,false],by decide⟩
def pin (j : Nat) : Int := -↑(date j)

structure Loss (x : Row) (t : Nat) : Prop where
  before : ∀u<t,tick (run x u)=decide (u%13=12) ∧ ¬alarm.fires (run x u)
  due : t%13=12
  low : run x t 0=false
  hit : alarm.fires (run x t)

theorem alarm_iff (x : Row) :
    alarm.fires x ↔ (x 0,x 1,x 2)=(false,true,false) := by
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ ⟨i,l⟩
  have u : i=0 ∨ i=1 ∨ i=2 := by change i<3 at l;omega
  rcases u with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

variable {x y : Row} {j i t : Nat}

theorem around (s : Stage y high) (l : t<26) :
    Aligned (run y t) (wave high) t ∧ Owns (run y t) (levels true t) := by
  have b : ∀i, 0≤i → i<0+t → Edge (levels true i) (levels true (i+1)) (wave high i) := by
    intro i _ d
    rw [localCard _ (by omega)]
    exact table true ⟨i,by omega⟩
  simpa only [Nat.zero_add] using through (levels true) t s.1 s.2 b

theorem noAlarm (s : Stage y high) (t : Nat) : ¬alarm.fires (run y t) := by
  let j := t/26
  let i := t%26
  have v : i<26 := by unfold i;omega
  have a : Stage (run y (26*j)) high := stageAt s (living j)
  obtain ⟨r,z,g,e⟩ := around a v
  have tab : ∀i : Fin 26,∀z∈levels true i.val,
      ((card true true i.val).1,z.testBit 0,z.testBit 1)≠(false,true,false) := by decide +kernel
  rw [alarm_iff,show t=26*j+i by unfold j i;omega,run_add,
    r.mid,localCard _ v,show run (run y (26*j)) i 1=z.testBit 0 from
      (e 0 (by decide)).symm,
    show run (run y (26*j)) i 2=z.testBit 1 from (e 1 (by decide)).symm]
  exact tab ⟨_,v⟩ _ g

theorem rimAt (s : Stage y high) (j : Nat) (l : i<26) (u : Nat) :
    run y (26*j+i) (-↑u)=(track u).1.testBit i := by
  rw [run_add]
  have a : Stage (run y (26*j)) high := stageAt s (living j)
  rw [(around a l).1 u,phase,bits,Nat.mod_eq_of_lt l]

theorem endFace (s : Stage y high) (j : Nat) :
    (run y (date j) 0,run y (date j) 1,run y (date j) 2)=(true,true,false) := by
  have a : Stage (run y (26*j)) high := stageAt s (living j)
  obtain ⟨f,z,g,e⟩ := around a (t:=25) (by decide)
  have tab : ∀v∈levels true 25,(v.testBit 0,v.testBit 1)=(true,false) := by decide +kernel
  rw [date,run_add,f.mid,show run (run y (26*j)) 25 1=z.testBit 0 from (e 0 (by decide)).symm,
    show run (run y (26*j)) 25 2=z.testBit 1 from (e 1 (by decide)).symm,tab _ g]
  rfl

theorem contact (s : Stage y high) (a : Rightmost x y (pin j)) (l : i≤j) :
    Pins (run x (26*i+24)) true (decide (i<j)) := by
  have g : Pins (run y (26*i+24)) true true := (reading s (living i)).1
  have d := a.after (26*i+24)
  unfold pin date at d
  refine ⟨?_,(d.2 0 (by omega)).trans g.center,(d.2 1 (by omega)).trans g.east⟩
  by_cases h : i<j
  · rw [d.2 _ (by omega),g.west,decide_eq_true h]
  have e := d.1
  rw [show -↑(26*j+25:Nat)+(↑(26*i+24:Nat):Int)= -1 by omega,g.west] at e
  rw [decide_eq_false h]
  exact (show ∀b : Bool,b≠false → b=true by decide) _ e

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
