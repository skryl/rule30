import Rule30.DoubleTapeStationQuiet
import Rule30.DoubleTapeCascadeFast
import Rule30.DoubleTapeCascadeRewind

/-! An observation-independent quiet prefix. If a guarded receiver
is present at any tick, the station cannot have fired recently.
No hypothesis on the earlier history or the source is needed.
The length of the zero train sets the exclusion horizon. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
open Ruler Two.Feedback.Five
open Direction.Cascade.Alarm (uniqueBand)
set_option Elab.async false

variable {x y z : Row} {p : Bool} {s : Script} {t n r : Nat}

def depth (t : Nat) := max 608 (13*((t+7)/8)+4)

private theorem extend (x : Row) (j : Int) (v : Nat) :
    ∃ z, ∀ i<j, frame z v i=x i := by
  refine ⟨FromRay.install x j v (shift x j),?_⟩
  intro i hi
  rw [FromRay.low _ _ _ _ _ hi,shift,Int.sub_add_cancel]

private theorem reconstruct (h : ∀ i : Int, 200-16*↑n≤i → i<200 →
    frame x (8*r) i=Direction.Cascade.profile 200 i)
    (i : Int) (lo : 200-16*↑n≤i) (hi : i<Direction.Cascade.anchor r-110*r) :
    x i=Direction.Cascade.profile (Direction.Cascade.anchor r) i := by
  have high (j : Int) (l : 200≤j) (_ : j<200+2*↑(8*r:Nat)) : x j=Direction.Cascade.pull x [] r j :=
    (Direction.Cascade.pull.upper _ _ _ _ l).symm
  have low (j : Int) (l : 200-16*↑n≤j) (u : j<200) :
      frame x (8*r) j=frame (Direction.Cascade.pull x [] r) (8*r) j := by
    rw [h _ l u,Direction.Cascade.pull.done _ _ _ _ u]
    rfl
  rw [uniqueBand high low _ lo (by unfold Direction.Cascade.anchor at hi;omega),
    Direction.Cascade.Alarm.pull.short _ _ _ hi]

theorem Strip.past (h : Strip y n) (atEnd : run x t=focus y n)
    (wide : 13*((t+7)/8)+4≤n) {w : Nat} (ex : Direction.Cascade.Alarm.Window.Excludes w) :
    ¬ Fits x (-30) 16 w := by
  let r := (t+7)/8
  let v := 8*r-t
  let b : Int := 8*n-t-200
  let i : Int := -30-b
  have small : v<8 := by unfold v r;omega
  obtain ⟨z,back⟩ := extend (shift x b) (200+2*t) v
  have endBand (j : Int) (lo : 200-16*↑n≤j) (hi : j<200) :
      frame z (8*r) j=Direction.Cascade.profile 200 j := by
    have e : frame (frame z v) t j=frame (shift x b) t j :=
      light_cone (fun _ _ _ => back _ (by omega))
    rw [show 8*r=v+t by unfold v r;omega,add,e,move,shift,frame,atEnd,focus,shift,
      show j+b+↑t+ -↑(8*n:Nat)=j-200 by unfold b;omega,
      h _ (by omega) (by omega),Direction.Cascade.profile,Direction.Cascade.profile,Int.sub_zero]
  intro a
  apply Direction.Cascade.Alarm.Window.quiet ex (x:=z) (i:=i)
    (j:=Direction.Cascade.anchor r) small (by unfold i b Direction.Cascade.anchor r;omega)
    (by unfold i b Direction.Cascade.anchor r;omega)
    (fun _ l u => reconstruct endBand _ (by unfold i b at *;omega)
      (by unfold i b at *;unfold Direction.Cascade.anchor r;omega))
  intro j hi
  rw [back _ (by unfold i b;omega),shift,show i+↑j+b= -30+↑j by unfold i;omega]
  exact a _ hi

theorem Wired.past (h : Wired y n p z) (atEnd : run x t=focus y n)
    (wide : 13*((t+7)/8)+4≤n) : ¬alarm.fires x :=
  fun a => Strip.past h.profile atEnd wide excluded (key a)

theorem Wired.prior (h : Wired y n p z) (atEnd : run x t=focus y n)
    (wide : 13*((t+7)/8)+4≤n) {u : Nat} (lt : u<t) : ¬alarm.fires (run x u) := by
  apply h.past (t:=t-u)
  · rw [←run_add,show u+(t-u)=t by omega,atEnd]
  omega

theorem Ready.all (h : Ready y n p s) (atEnd : run x t=focus y n)
    (wide : depth t≤n) (u : Nat) :
    alarm.fires (run x u) ↔
    ∃ k, u=t+wait n+303*k ∧ s k=true ∧ state s (act p (y 0)) k=false := by
  by_cases early : u<t
  · exact iff_of_false (h.prior atEnd (by unfold depth at wide;omega) early) (by rintro ⟨_,_,_⟩;omega)
  rw [show u=t+(u-t) by omega,run_add,atEnd,h.detect]
  exact exists_congr (fun _ => and_congr (by omega) Iff.rfl)

theorem Ready.every (h : Ready y n p high) (atEnd : run x t=focus y n)
    (wide : depth t≤n) (u : Nat) :
    alarm.fires (run x u) ↔
    ∃ k, u=t+wait n+606*k+offset (act p (y 0)) := by
  by_cases early : u<t
  · exact iff_of_false (h.prior atEnd (by unfold depth at wide;omega) early) (by rintro ⟨_,_⟩;omega)
  rw [show u=t+(u-t) by omega,run_add,atEnd]
  by_cases a : u-t<wait n
  · exact iff_of_false (h.quiet a) (by rintro ⟨_,_⟩;omega)
  rw [show u-t=wait n+(u-t-wait n) by omega,h.count]
  exact exists_congr (fun _ => by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station.Port
