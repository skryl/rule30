import Rule30.TagRelayApexSpareDetect
import Rule30.TagRelayApexSpareData

/-! On all cyclic scripts built from decrement, hold and increment, give the precise necessary and sufficient condition for unbounded reports. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

open Guardian (Faults)
open Rule30.Packet (Has)

open Beacon.Long (count)
open HiddenTile.Ivy.Fifo (line)
variable {s : Script}

/-- Silence or unbounded recurrence is a property of the original queue
and the actual opportunities to launch, even if every launched packet
has both high cells reset. -/
theorem recurrent (g : Start x (play s) (permit s) r) (a : Faults) (b : Mask) :
    (∀u,∃t,u≤t ∧ Rescue.signal count (trial x a b) t) ↔
      (∃k,line (source s) (tape r) k=[]) ∧ Clear.Fair (permit s) b := by
  constructor
  · intro h
    obtain ⟨t,_,q⟩ := h 0
    obtain ⟨k,_,e,_⟩ := (reported g a b t).mp q
    refine ⟨⟨k,(simulates (source s) (agrees s) r k).symm.trans e⟩,?_⟩
    intro j
    obtain ⟨w,l,z⟩ := h (length*j)
    obtain ⟨n,rfl,_,p⟩ := (reported g a b w).mp z
    exact ⟨n,by unfold length at l;omega,p⟩
  rintro ⟨⟨k,h⟩,f⟩ u
  obtain ⟨j,l,z⟩ := f (k+u)
  rw [←simulates (source s) (agrees s)] at h
  exact ⟨length*j,by unfold length;omega,(reported g a b _).mpr
    ⟨j,rfl,remains h _ (by omega),z⟩⟩

theorem common (s : Script) :
    ∃e : Encoding,∀(r : Active) (a : Faults) (b : Mask),
      let v := trial (e.row (tape r)) a b
      (∀k,readQueue (play s) k (v (length*k+662))=line (source s) (tape r) k) ∧
      (∀t p,Rescue.classify count v t p ↔ ∃n,t=length*n ∧
        (line (source s) (tape r) n=[] ∧ live (permit s) b n=true) ∧ a n=p) ∧
      ((∀u,∃t,u≤t ∧ Rescue.signal count v t) ↔
        (∃k,line (source s) (tape r) k=[]) ∧ Clear.Fair (permit s) b) := by
  obtain ⟨e,h⟩ := installed s
  refine ⟨e,fun r a b => ⟨fun k => ?_,fun t p => ?_,recurrent (h r) a b⟩⟩
  · exact (decoded (h r) a b k).1.trans (simulates (source s) (agrees s) r k)
  simp only [classified (h r),simulates (source s) (agrees s)]

/-- When no site is interrupted, all claims apply directly to a standard
Rule 30 orbit, with the original source, a fixed detector and no clock input. -/
theorem physical (s : Script) :
    ∃e : Encoding,∀r : Active,
      (∀k,readQueue (play s) k (run (e.row (tape r)) (length*k+662))=line (source s) (tape r) k) ∧
      (∀t,Rescue.signal count (run (e.row (tape r))) t ↔
        ∃n,t=length*n ∧ line (source s) (tape r) n=[] ∧ permit s n=true) := by
  obtain ⟨e,h⟩ := installed s
  refine ⟨e,fun r => ⟨fun k => ?_,fun t => ?_⟩⟩
  · rw [←clean,(decoded (h r) _ _ k).1,simulates (source s) (agrees s)]
  have u : live (permit s) (fun _ => false)=permit s := by
    funext n;cases n <;> simp [live]
  have w := reported (h r) (fun _ => .pass) (fun _ => false) t
  have p : trial (e.row (tape r)) (fun _ => .pass) (fun _ => false)=run (e.row (tape r)) :=
    funext (clean _)
  simpa only [u,p,simulates (source s) (agrees s)] using w

end Repeater.Spare


end Rule30.TagRelay.Apex
