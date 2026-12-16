import Rule30.TagRelayApexSpareEdit
import Rule30.TagRelayApexRescueSignal
import Rule30.TagRelayApexFeedbackReceive

/-! Two fixed columns suffice to diagnose every emitted packet without schedule or phase advice, including the fully blanked ones. -/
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

open Sustain (arriving)
open Fixed (tone)
open Beacon.Long (count)

private theorem profile {v : Receiver} (g : Ready x (route v n y) i) (a : Mode) (h : 148≤n)
    (u : t≤2161+9*n) :
    flight x a t sensor=Feedback.profile i a t := by
  have d := Beacon.hears g h u
  by_cases e : i=5
  · subst i
    cases a
    · rw [pass]
      exact d
    · rw [nick]
      exact Loss.observe g h u
    rw [blank,Loss.Blank.observe g h u,Feedback.profile,show arriving 5 .blank=6 by decide,
      if_neg (by simp),tone,if_neg (by simp)]
  have c : Guardian.clear a (run x 2066)=run x 2066 := by
    cases a
    · exact Guardian.pass _
    · rw [Guardian.nick,Loss.unchanged g h e]
    rw [Guardian.blank,Loss.Blank.unchanged g h e]
  have p : Feedback.profile i a t=tone i t := by simp [Feedback.profile,arriving,e]
  rw [flight,c,←run_add,p]
  split
  · exact d
  rw [Nat.add_sub_of_le (by omega),d]

theorem column (g : Start x f m r) (a : Faults) (b : Mask) (n t : Nat)
    (l : t≤394912) :
    trial x a b (length*n+t) sensor=Feedback.profile (code f (live m b) r n) (a n) t := by
  have c := active g a b n
  rw [atTick _ _ _ _ (by unfold length;omega),slice,if_neg (by omega)]
  let s := script (command f m n)
  have h : Bridge.gap s=43639 := by
    rw [Bridge.gap,show Sixteen.Switch.distance s=42240 from
      (Sixteen.Switch.geometry (Bridge.target _)).2]
  change Ready _ (Bridge.drive s _) _ at c
  rw [Bridge.drive,Cross.issue] at c
  exact profile c (a n) (by omega) (by omega)

theorem secondary (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) :
    trial x a b (length*n+2075) (-871)=false ↔ code f (live m b) r n=5 ∧ a n≠.nick := by
  rw [atTick _ _ _ _ (by decide),slice,if_neg (by omega),flight,if_neg (by decide)]
  have c := active g a b n
  change Ready _ (Bridge.drive (script (command f m n)) _) _ at c
  rw [Bridge.drive,Cross.issue] at c
  exact Rescue.wire c (by unfold Bridge.gap;omega) (a n)

theorem quiet (g : Start x f m r) (a : Faults) (b : Mask) (n j : Nat)
    (l : 22≤j) (u : j≤423) : trial x a b (length*n+length+j) sensor=false := by
  rw [←Nat.mul_succ]
  exact Rescue.quiet (i:=arriving (code f (live m b) r (n+1)) (a (n+1)))
    (e:=decide (a (n+1)=.nick)) (d:=394912)
    (column g a b (n+1)) (by decide) j l u

theorem synced (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) (l : t<length) :
    Rescue.clock count (trial x a b) (length*n+t) ↔ t=0 :=
  Rescue.aligned (i:=arriving (code f (live m b) r n) (a n)) (e:=decide (a n=.nick))
    (d:=394912) (by decide) (by decide) (by decide) (column g a b n) (quiet g a b n) l

theorem within (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) (l : t<length) :
    Rescue.signal count (trial x a b) (length*n+t) ↔
      t=0 ∧ queue f r n=[] ∧ live m b n=true := by
  rw [←armed]
  exact Rescue.report (synced g a b n l) (secondary g a b n)
    (by rw [column g a b _ _ (by decide)];exact Rescue.nick_iff _ _)

theorem diagnosed (g : Start x f m r) (a : Faults) (b : Mask) (n : Nat) (l : t<length)
    (p : Mode) :
    Rescue.classify count (trial x a b) (length*n+t) p ↔
      t=0 ∧ (queue f r n=[] ∧ live m b n=true) ∧ a n=p := by
  rw [←armed]
  exact Rescue.diagnosis (synced g a b n l) (secondary g a b n)
    (by rw [column g a b _ _ (by decide)];exact Rescue.nick_iff _ _)
    (by rw [column g a b _ _ (by decide)];exact Rescue.pass_iff _ _) p

theorem reported (g : Start x f m r) (a : Faults) (b : Mask) (t : Nat) :
    Rescue.signal count (trial x a b) t ↔ ∃n,t=length*n ∧ queue f r n=[] ∧ live m b n=true := by
  constructor
  · intro h
    have d := Nat.div_add_mod t length
    obtain ⟨u,v⟩ := (within g a b (t/length) (Nat.mod_lt t (by decide))).mp (by rwa [d])
    rw [u,Nat.add_zero] at d
    exact ⟨_,d.symm,v⟩
  rintro ⟨n,rfl,h⟩
  exact (within g a b n (show 0<length by decide)).mpr ⟨rfl,h⟩

theorem classified (g : Start x f m r) (a : Faults) (b : Mask) (t : Nat) (p : Mode) :
    Rescue.classify count (trial x a b) t p ↔
      ∃n,t=length*n ∧ (queue f r n=[] ∧ live m b n=true) ∧ a n=p := by
  constructor
  · intro h
    have d := Nat.div_add_mod t length
    obtain ⟨u,v⟩ := (diagnosed g a b (t/length) (Nat.mod_lt t (by decide)) p).mp (by rwa [d])
    rw [u,Nat.add_zero] at d
    exact ⟨_,d.symm,v⟩
  rintro ⟨n,rfl,h⟩
  exact (diagnosed g a b n (show 0<length by decide) p).mpr ⟨rfl,h⟩

end Repeater.Spare


end Rule30.TagRelay.Apex
