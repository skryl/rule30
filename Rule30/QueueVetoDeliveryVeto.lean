import Rule30.QueueVetoDeliveryStation

/-! Flip just the generated eastern operand at the later launch.
Its flipped value crosses the same gap and acts through the same
gate. The positive loses every alarm and the quiet control reports. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardRetry (program current input tag source)
open CyclicScan
open Watched (alarm)

def flipped (s : Stage) := Duet.change s.plate s.r true

theorem Stage.reversed (s : Stage) :
    Coupler.Panel (frame (flipped s) s.endAt) (s.j-31) ∧
    frame (flipped s) s.endAt s.j=value (!s.a) s.b := by
  have d : flipped s s.r= !s.a := by rw [flipped,Duet.change.bit,s.path.head,Bool.xor_true]
  have e (i : Int) (l : i<s.r) : flipped s i=s.plate i :=
    Duet.change.other _ _ _ (by omega)
  exact ⟨s.panel.free (fun i l => s.path.west d e i (by unfold j at l;omega)),
    (s.path.redirect d e).output⟩

variable (b : Bool) (n : Nat)
def single := Duet.change (run (row b n) (last b n).t)
  (point b n (last b n).t (last b n).stage.r) true
def diagnostic (t : Nat) := if t<(last b n).t then run (row b n) t else
  run (single b n) (t-(last b n).t)

theorem viewed (i : Int) :
    single b n (point b n (last b n).t i)=flipped (last b n).stage i := by
  let w := last b n
  have h (j : Int) : run (row b n) w.t (point b n w.t j)=w.stage.plate j :=
    (physical ..).trans (congrFun w.actual j)
  rw [single,flipped]
  by_cases v : i=(last b n).stage.r
  · rw [v,Duet.change.bit,Duet.change.bit,h]
  rw [Duet.change.other _ _ _ (by unfold point;omega),Duet.change.other _ _ _ v,h]

theorem progressed (t : Nat) (i : Int) :
    run (single b n) t (point b n ((last b n).t+t) i)=
      frame (flipped (last b n).stage) t i := by
  let w := last b n
  have h : single b n=Copper.place (flipped w.stage) (shift b n-↑w.t) := by
    funext j
    have u := viewed b n (shift b n-↑w.t+j)
    rw [show point b n w.t (shift b n-↑w.t+j)=j by unfold point;omega] at u
    exact u
  rw [h,Copper.translate,frame,point]
  congr 1;unfold w;omega

theorem redirected :
    let s := (last b n).stage
    let q : Int := 41*↑(links b n)
    Coupler.Panel (run (single b n) s.endAt) q ∧
    run (single b n) s.endAt (q+31)=(!b) := by
  let w := last b n
  have e (i : Int) :
      run (single b n) w.stage.endAt (41*↑(links b n)+i)=
        frame (flipped w.stage) w.stage.endAt (w.stage.j-31+i) := by
    rw [←progressed]
    congr 1
    unfold point shift Job.station Job.atWire w;omega
  obtain ⟨g,z⟩ := w.stage.reversed
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [Int.sub_eq_add_neg,e,←Int.sub_eq_add_neg]
    exact g.1 i
  · intro i l
    rw [Int.add_assoc,e,←Int.add_assoc]
    exact g.2 _ l
  rw [e,Int.sub_add_cancel,z]
  change value (!(!b)) false=(!b)
  cases b <;> rfl

theorem veto (t : Nat) : ¬alarm.fires (diagnostic false n t) := by
  let w := last false n
  by_cases a : t<w.t
  · rw [diagnostic,if_pos a]
    exact noPremature _ _ _ (by unfold due Job.atWire;unfold w at a;omega)
  obtain ⟨p,g⟩ := redirected false n
  rw [diagnostic,if_neg a,atZero,show (0:Int)=
    41*↑(links false n)-41*↑(links false n) by omega]
  by_cases h : t-w.t<w.stage.endAt
  · have r : w.stage.endAt<links false n := by unfold links Job.atWire w;omega
    obtain ⟨_,_,_,e⟩ := Copper.clean p.1 r
    exact e _ h
  rw [show t-(last false n).t=w.stage.endAt+(t-w.t-w.stage.endAt) by unfold w at *;omega,
      run_add]
  exact (p.block g).1 _ _

theorem release :
    alarm.fires (diagnostic true n (due true n)) ∧
    ∀t<due true n, ¬alarm.fires (diagnostic true n t) := by
  let w := last true n
  obtain ⟨p,g⟩ := redirected true n
  have r : w.stage.endAt<links true n := by unfold links Job.atWire w;omega
  have z := (Copper.announce p (Copper.clean p.1 r) g).1
  rw [Int.sub_self] at z
  constructor
  · rw [diagnostic,if_neg (by unfold due Job.atWire;omega),atZero,
      show due true n-(last true n).t=w.stage.endAt+(72+129*links true n)
        by unfold due Job.atWire w;omega]
    exact z.1
  intro t l
  rw [diagnostic]
  split
  · exact never n t
  rw [atZero]
  exact z.2 _ (by unfold due Job.atWire at l;omega)

end Rule30.QueueVeto.Delivery
