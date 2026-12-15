import Rule30.DoubleTapePentWatchGap
import Rule30.DoubleTapeQuadWatchRead

/-! A fixed word on sites −6568 through −1 reads state zero on a
selected five-state turn. A guard against early or late hits works
for every pair of consecutive ten-command passes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Quad.Watch (window window_iff)

def turn (s : State) : State := s+1
def word (j : Int) :=
  if j< -2 then (table turn).make empty (j+2) else (raw 0).testBit (j+2).toNat

def alarm : Detector := window word 6568 (by decide)

variable {x y : Row} {q r : State} {p u : Loop} {t : Nat}

theorem cost (f : State → State) : (table f).device.cost=10 := by
  have h := table_period f
  unfold Loop.period at h
  omega

theorem fires : alarm.fires x ↔ Site x (table turn) 0 := by
  rw [alarm,window_iff]
  constructor
  · intro e
    have z : Fits x (-2) 2 (raw 0) := by
      intro i hi
      rw [e _ (by omega) (by omega),word,if_neg (by omega),
        show (-2+↑i+2:Int).toNat=i by omega]
    refine ⟨cost _,?_,z,fun i l u => False.elim (Nat.not_lt_of_le u l)⟩
    intro j lo hi
    rw [shift,e _ (by omega) (by omega),word,if_pos (by omega),
      show j+ -2+2=j by omega]
  rintro ⟨_,a,b⟩ j lo hi
  unfold word
  split
  · have e := a (j+2) (by omega) (by omega)
    rwa [shift,show j+2+ -2=j by omega] at e
  have e := b.now (j+2).toNat (by change _<2;omega)
  rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at e

theorem Site.detect (a : Site x (table turn) q) :
    alarm.fires x ↔ q=0 := by
  rw [fires]
  exact ⟨fun b => a.2.2.readout.symm.trans b.2.2.readout,by rintro rfl;exact a⟩

theorem Site.miss (a : Site x p q) (l : p.next 0≠1) : ¬alarm.fires x := by
  intro f
  have b := fires.mp f
  have e := a.2.2.readout.symm.trans b.2.2.readout
  have v := a.output.readout.symm.trans b.output.readout
  rw [e,table_next] at v
  exact l v

theorem Site.aligned (a : Site x p q) (b : Site (run x 6566) u r)
    (l : t<6566) (h : alarm.fires (run x t)) : t=0 := by
  have c := fires.mp h
  by_cases s : t≤4166
  · exact a.gap c s
  have g : Site (run (run x t) (6566-t)) u r := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact b
  have z := c.gap g (by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
