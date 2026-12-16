import Rule30.TagRelayApexSpareExample
import Rule30.TagRelayApexSolo

/-! At a single fixed site, distinguish every generated packet and identify its damage status, without a supplied clock or observation horizon. -/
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

theorem frame (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    Solo.Frame (trial x a b) (length*k) 394912 (code f (live m b) r k) (a k) := by
  have c := active g a b k
  let s := script (command f m k)
  have h : Bridge.gap s=43639 := by
    rw [Bridge.gap,show Sixteen.Switch.distance s=42240 from
      (Sixteen.Switch.geometry (Bridge.target _)).2]
  change Ready _ (Bridge.drive s _) _ at c
  rw [Bridge.drive,Cross.issue] at c
  rw [show 394912=2161+9*Bridge.gap s by omega]
  apply Solo.frame c (by omega) (a k)
  intro j l
  rw [atTick _ _ _ _ (by unfold length;omega),slice,if_neg (by omega),flight]

theorem gapAfter (g : Start x f m r) (a : Faults) (b : Mask) (k j : Nat)
    (l : 22≤j) (u : j≤436) : trial x a b (length*k+length+j) Solo.site=false := by
  rw [←Nat.mul_succ]
  exact (frame g a b (k+1)).blank j l u

theorem agreement (g : Start x f m r) (a : Faults) (b : Mask) (t : Nat) :
    Solo.signal count (trial x a b) t ↔ Rescue.signal count (trial x a b) t := by
  have l := Nat.mod_lt t (show 0<length by decide)
  have h := Solo.exactly (m:=count) (by decide) (by decide) (by decide)
    (frame g a b (t/length)) (gapAfter g a b _) l
  have w := within g a b (t/length) l
  rw [Nat.div_add_mod,armed] at h
  rw [Nat.div_add_mod] at w
  exact h.trans w.symm

theorem status (g : Start x f m r) (a : Faults) (b : Mask) (t : Nat) (p : Mode) :
    Solo.classify count (trial x a b) t p ↔ Rescue.classify count (trial x a b) t p := by
  have l := Nat.mod_lt t (show 0<length by decide)
  have h := Solo.diagnosis (m:=count) (by decide) (by decide) (by decide)
    (frame g a b (t/length)) (gapAfter g a b _) l p
  have w := diagnosed g a b (t/length) l p
  rw [Nat.div_add_mod,armed] at h
  rw [Nat.div_add_mod] at w
  exact h.trans w.symm

theorem alone (s : Script) :
    ∃e : Encoding,∀(r : Active) (a : Faults) (b : Mask),
      let v := trial (e.row (tape r)) a b
      (∀t p,Solo.classify count v t p ↔ ∃n,t=length*n ∧
        (line (source s) (tape r) n=[] ∧ live (permit s) b n=true) ∧ a n=p) ∧
      ((∀u,∃t,u≤t ∧ Solo.signal count v t) ↔
        (∃k,line (source s) (tape r) k=[]) ∧ Clear.Fair (permit s) b) := by
  obtain ⟨e,h⟩ := installed s
  refine ⟨e,fun r a b => ⟨fun t p => ?_,?_⟩⟩
  · simp only [status (h r),classified (h r),simulates (source s) (agrees s)]
  simp only [agreement (h r),recurrent (h r)]

end Repeater.Spare


end Rule30.TagRelay.Apex
