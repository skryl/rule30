import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorBits

/-!
Exclude false reports on the whole trajectory before the first command.
The initial 91 offsets and the crossing scans quantify over
every possible choice of all later operand bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Detector
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d : Bool}

theorem quiet (h : Waiting x n k b a i) (l : 27≤k) (e : t<1092) :
    ¬ Monitor.Event (steps x t) (n+215+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have f := (Horizon.exact_word _).mpr h.pulses.split.1.future
  exact Monitor.checked (window h.data) f (clear (a i)) e

/-- The initial incomplete pass. With one possible offset handled
separately, whole pulses reduce this to a 12-tick scan. -/
theorem fragment (h : Waiting x n k b a i) (l : 54≤k) (e : 12*r+t<1092)
    (g : r=27 ∨ 54≤r ∨ 118≤k) : ¬ Monitor.Event (steps x t) (n+(215+12*r)+t) := by
  by_cases q : r=27
  · subst r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 27≤k by omega)
    have f := (Horizon.exact_word _).mpr h.pulses.split.1.future
    exact Monitor.checked (window h.data) f (shifted (a i)) (by omega : t<768)
  let u := t/12
  let v := t%12
  have y : t=12*u+v := by unfold u v;omega
  have z : v<12 := by unfold v;omega
  rw [show k=u+(12+(k-u-12)) by omega] at h
  have w := h.consume
  have f := (Horizon.exact_word _).mpr w.pulses.split.1.future
  rw [show n+(215+12*r)+t=n+(215+12*(r+u))+v by omega,
    show t=12*u+v by omega,steps_add]
  exact Monitor.checked (window w.data) f (initialChecks (a i) ⟨r+u,by omega⟩) z

private theorem lead (hn : 2≤n) (h : Ready x n true a i) :
    Mark (steps x 168) (n+240) (pattern 3) ∧
    Window (steps x 168) (n+240) 504 (bytes (a i) >>> 240).testBit := by
  have d := h.data.trans (supply a i)
  obtain ⟨q,c⟩ := (launch true).issue hn h.live d
  have m : drop (steps x 168) (n+240)=drop x (n+240) := by
    rw [Repeat.before,show trace _ _ _=stack 14 from q,(launch true).after d,block,payload,
        Weight.waiting,Weight.waiting,Weight.waiting,unchanged]
  refine ⟨c,?_⟩
  intro j l
  rw [Nat.testBit_shiftRight,show steps x 168 (n+240+j)=x (n+240+j) from congrFun m j,Nat.add_assoc]
  exact window h.data _ (by omega)

theorem imminent (hn : 2≤n) (h : Ready x n b a i) (r : t<455) :
    ¬ Monitor.Event (steps x t) (n+215+t) := by
  have f := (Horizon.exact_word _).mpr h.live.future
  cases b
  · exact Monitor.checked (window h.data) f (active false (a i)) r
  by_cases m : t<168
  · exact Monitor.checked (window h.data) f (active true (a i)) m
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 168≤t by omega)
  obtain ⟨p,q⟩ := lead hn h
  rw [steps_add,show n+215+(168+l)=n+240+143+l by omega]
  exact Monitor.checked q ((Horizon.exact_word _).mpr p.future) (second (a i)) (by omega : l<287)

/-- At every monitor, the final pass starts at the marker and all
earlier full or partial passes start with at least twenty-seven pulses. -/
theorem before (hn : 2≤n) (h : Waiting x n k false a 0) (c : k%27=0) (hk : 54≤k)
    (g : t<1092*(k/27)+768*l+455) : ¬ Monitor.Event (steps x t) (n+215+t+324*l) := by
  let j := (t+324*l)/1092
  let r := (t+324*l)%1092
  have e : 1092*j+r=t+324*l := by unfold j r;omega
  have m : r<1092 := by unfold r;omega
  have f := Waiting.many hn h j
  by_cases p : r≤t
  · let u := (t-r)/12
    have y : t=12*u+r := by unfold u;omega
    rw [show k+64*j=u+27*(k/27+l-j) by omega] at f
    have w := f.consume
    rw [show n+215+t+324*l=n+1092*j+215+r by omega,y,steps_add]
    by_cases q : j<k/27+l
    · exact quiet w (by omega) (by omega)
    rw [show k/27+l-j=0 by omega] at w
    exact imminent (by omega) w.ready (by omega)
  let u := (r-t)/12
  have y : r=12*u+t := by unfold u;omega
  rw [show n+215+t+324*l=n+1092*j+(215+12*u)+t by omega]
  exact fragment f (by omega) (by omega) (by
    by_cases a : j=0
    · have f : u=27*l := by omega
      omega
    omega)

theorem respond (hn : 2≤n) (h : Ready x n b a i) :
    Future (steps x 455) (n+670) (Monitor.packet (!b) (a i)) := by
  have e := Monitor.packetAt (by omega) (Ready.load hn h)
  rw [←steps_add] at e
  exact e

end Field.Pair.Prime.SixPulse.Command.Nor.Detector

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
