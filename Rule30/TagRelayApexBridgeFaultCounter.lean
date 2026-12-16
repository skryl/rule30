import Rule30.TagRelayApexBridgeFaultDetect
import Rule30.HiddenTileHollyApexClearResult

/-! Two physical losses on one cyclic tag counter. Pending-output loss delays emission. In-flight damage leaves a separately detectable reading. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Sixteen.Switch (Table)
namespace Bridge.Fault.Dual
open Repeater (Mask)
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble} {F : Nat → Table}


open Repeater (Feed Mask Active Script Start play permit source installed position phase here queue hit)
open Repeater.Clear (live Fair burst allOpen)
open HiddenTile.Ivy.Fifo (line)
open Beacon.Long (program)
variable {f : Feed} {m : Mask} {r : Active} {s : Script}

abbrev tables (f : Feed) (m : Mask) := Repeater.apply f m
abbrev initial (f : Feed) (m : Mask) (r : Active) := phase (here f m r 0)

theorem start (g : Start x f m r) : Ready x (Stream.tape (program (tables f m)) 0) (initial f m r) :=
  g

theorem identity (f : Feed) (m b : Mask) (r : Active) (n : Nat) :
    label (tables f m) b (initial f m r) n=phase (here f (live m b) r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label,ih,tables,Repeater.Clear.produces,here,here,live]
    exact (by decide +kernel : ∀v : Nibble,∀u q : Bool,
      (if q then Repeater.Clear.silence (phase (Repeater.pending u v)) else phase (Repeater.pending u v))=
        phase (Repeater.pending (u && !q) v)) _ _ _

theorem visit (g : Start x f m r) (a b : Mask) (n : Nat) :
    Repeater.Visit (board x a b n) f m n (here f (live m b) r n) := by
  have v := resume (start g) a b n
  rw [identity] at v
  exact v

theorem data (g : Start x f m r) (a b : Mask) (n : Nat) :
    Repeater.raw (trial x a b (L*n+662))=(here f (live m b) r n).val ∧
    (Repeater.flag (trial x a b (L*n+662))=true ↔ queue f r n=[] ∧ live m b n=true) ∧
    Repeater.readWord (f (n/13)) (n%13) (here f (live m b) r n)=queue f r n := by
  have v := visit g a b n
  rw [atTick _ _ _ _ (by decide),segment,if_neg (by omega),attempt,Loss.trial,
    if_pos (by decide : 662<2066),ite_self,v.fields.2.2,v.fields.2.1,decide_eq_true_eq,hit]
  exact ⟨rfl,Iff.rfl,(Repeater.displayState _ _ _ _).2.1⟩

theorem sent (g : Start x f m r) (a b : Mask) (n : Nat) :
    Rule30.Packet.Has (generated x a b n) (-877) 4
      (if queue f r n=[] ∧ live m b n=true then 6 else 0) := by
  have z := emission (start g) a b n
  simpa only [identity,Repeater.alarm,hit] using z

theorem intact (g : Start x f m r) (a b : Mask) (dense : Bool) (t : Nat) :
    Loss.Detect.test Beacon.Long.count dense false (trial x a b) t ↔
      ∃n,t=L*n+2109 ∧ (queue f r n=[] ∧ live m b n=true) ∧ a n=false := by
  rw [heard (start g)]
  simp only [identity,Repeater.alarm,hit,Bool.false_eq_true,if_false]

theorem counter (g : Start x f m r) (a b : Mask) (dense : Bool) (t : Nat) :
    Loss.Detect.report Beacon.Long.count dense (trial x a b) t ↔
      ∃n,t=L*n+2104 ∧ queue f r n=[] ∧ live m b n=true := by
  rw [delivered (start g)]
  simp only [identity,Repeater.alarm,hit]

theorem eventual (g : Start x (play s) (permit s) r) (a b : Mask)
    (h : Fair (permit s) b) (dense : Bool) (u : Nat) :
    (∃t,u≤t ∧ Loss.Detect.report Beacon.Long.count dense (trial x a b) t)
      ↔ ∃k,line (source s) (Repeater.tape r) k=[] := by
  constructor
  · rintro ⟨t,_,p⟩
    obtain ⟨k,_,q,_⟩ := (counter g a b dense t).mp p
    exact ⟨k,(Repeater.simulates (source s) (Repeater.agrees s) r k).symm.trans q⟩
  rintro ⟨k,q⟩
  obtain ⟨j,l,w⟩ := h (k+u)
  rw [←Repeater.simulates (source s) (Repeater.agrees s)] at q
  exact ⟨L*j+2104,by unfold L Repeater.length;omega,
    (counter g _ _ _ _).mpr ⟨j,rfl,Repeater.remains q _ (by omega),w⟩⟩

theorem common (s : Script) :
    ∃e : Encoding,∀(r : Active) (a b : Mask),Fair (permit s) b → ∀(dense : Bool) (u : Nat),
      (∃t,u≤t ∧ Loss.Detect.report Beacon.Long.count dense (trial (e.row (Repeater.tape r)) a b) t) ↔
        ∃k,line (source s) (Repeater.tape r) k=[] := by
  obtain ⟨e,h⟩ := installed s
  exact ⟨e,fun r => eventual (h r)⟩

end Bridge.Fault.Dual


end Rule30.TagRelay.Apex
