import Rule30.ForwardLoomBlinkStage

/-! The release pin is an ordinary cell one tick after the
contact. A low at the pin arms the unique stationary report.
The two cells immediately below the head are fixed at contact.
An arbitrary suffix can be supplied above the head. -/
namespace Rule30.ForwardLoom.Blink
open Balance (Station)
open Scale (detector)
open Ruler (frame)

variable (t : Nat) (x : Row)

def site := (stage t).point+1
def ray := site t-↑t
def preset := Glass.set (Glass.set x (ray t-1) t false) (ray t-2) t true
def start := (stage t).stage (preset t x)
def touch := run (start t x) t
def release := run (start t x) (t+1)
def clocked := t+1+finish t

theorem align : (stage t).ray=ray t-2 := by
  rw [Station.ray,date]
  unfold ray site
  omega

theorem top (i : Int) (h : ray t≤i) : start t x i=x i := by
  have z := align t
  apply Eq.trans ((stage t).restored (preset t x) |>.2 0 (by omega) i
    (by unfold Station.ray at z;omega))
  change preset t x i=x i
  rw [preset,Glass.above _ _ _ _ _ (by omega),Glass.above _ _ _ _ _ (by omega)]

theorem pinned :
    touch t x (site t-2)=true ∧ touch t x (site t-1)=false ∧
      touch t x (site t)=run x t (site t) := by
  have a (i : Int) (h : ray t-2≤i) : frame (start t x) t i=frame (preset t x) t i := by
    have z := align t
    rw [start,frame,frame]
    exact ((stage t).restored _).2 t (by rw [date];omega) _
      (by unfold Station.ray at z;omega)
  have z (d : Int) (h : 0≤d) (l : d≤2) :
      touch t x (site t-d)=frame (preset t x) t (ray t-d) := by
    rw [←a _ (by omega),frame,ray,show site t-↑t-d+↑t=site t-d by omega]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [z 2 (by omega) (by omega),preset,Glass.fixed]
  · rw [z 1 (by omega) (by omega),preset,Glass.higher _ _ _ _ _ _ (by omega),Glass.fixed]
  have h := z 0 (by omega) (by omega)
  rw [Int.sub_zero,Int.sub_zero,preset,Glass.higher _ _ _ _ _ _ (by omega),
    Glass.higher _ _ _ _ _ _ (by omega),frame,ray,Int.sub_add_cancel] at h
  exact h

theorem delivered : release t x (stage t).point=(!touch t x (site t)) := by
  obtain ⟨a,g,_⟩ := pinned t x
  rw [show (stage t).point=site t-1 by rw [site];omega]
  change step (touch t x) (site t-1)=_
  rw [step,show site t-1-1=site t-2 by omega,Int.sub_add_cancel,a,g,localRule]
  simp

theorem receiver :
    release t x=Balance.board (run (preset t x) (t+1)) (stage t).tape (stage t).threshold := by
  rw [release,start,←date,((stage t).restored _).1]

theorem setup :
    Balance.Setup (release t x) (stage t).tape (stage t).threshold := by
  rw [receiver]
  exact Balance.ready ..

theorem time (u : Nat) :
    detector.fires (run (start t x) u) ↔ u=clocked t ∧ touch t x (site t)=true := by
  by_cases h : u<t+1
  · have z : ¬detector.fires (run (start t x) u) :=
      (stage t).before _ (by rw [date];omega)
    simp [z,show u≠clocked t by unfold clocked;omega]
  have a := late (setup t x) (u-(t+1))
  rw [delivered,release,←run_add,Nat.add_sub_of_le (by omega)] at a
  rw [a,clocked]
  simp
  omega

end Rule30.ForwardLoom.Blink
