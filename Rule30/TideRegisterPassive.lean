import Rule30.TideRegisterLoss

/-! A precise obstruction for passive use of this particular port.
On the first arriving request site 33 must actually change relative
to the free Rule 30 step. An unchanged orbit cannot meet this
interface while reporting a halt. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
open Rule30.TideKernel.Watch.RepeatPort (symbol)
open DoubleRelay.Bobbin.Track
variable {z : Row}
variable {s : Wire} {m : Movie}

theorem standing (a : wide t n=true) (e : t%22=11) : n.testBit 27=true := by
  have q : ∀i : Fin 512,(Rule30.TideKernel.Watch.upper 11).testBit i.val=true →
      (Rule30.TideKernel.Watch.plain 11 i.val).testBit 27=true := by decide +kernel
  obtain ⟨i,h,w⟩ := Rule30.TideKernel.Watch.packedWide a e
  exact (Rule30.TideKernel.Watch.pulse (show n%2^36=
    Rule30.TideKernel.Watch.plain 11 i.val%2^36 by rw [←w,Nat.mod_mod])).trans (q i h)

theorem Link.change (h : Link s m) (z : ∀u,u<t+1 → inputAt s u≠some true)
    (e : inputAt s (t+1)=some true) :
    Rule30.step (m t) 33=true ∧ m (t+1) 33=false := by
  obtain ⟨l,a,_⟩ := schedule e
  have q : wide (t+1) (advance m t)=true :=
    nextWide (h.steady (by omega) (fun u f => z u (by omega)))
  constructor
  · exact (h.raw (by omega) (by decide : 27<36)).trans (standing q a)
  rw [h.next t (by omega) _ (by decide),e]
  rfl

theorem Link.witness (h : Link s m) (g : heard (output m)) :
    ∃t,374≤t ∧ (t+1)%22=11 ∧ Rule30.step (m t) 33=true ∧ m (t+1) 33=false ∧
      First (output m) (t+1+101) := by
  obtain ⟨n,r⟩ := h.detect.mp g
  have a : ∃t,inputAt s t=some true := ⟨_,(event s n).trans r⟩
  obtain ⟨t,z,e⟩ := least a
  obtain ⟨l,d,_⟩ := schedule e
  cases t with
  | zero => omega
  | succ t =>
    have v := h.change z e
    exact ⟨t,by omega,d,v.1,v.2,h.receipt z e⟩

theorem Link.passive (h : Link s m)
    (u : ∀t,374≤t → (t+1)%22=11 → m (t+1) 33=Rule30.step (m t) 33) :
    ¬heard (output m) := by
  intro g
  obtain ⟨t,l,e,a,b,_⟩ := h.witness g
  rw [u t l e,a] at b
  contradiction

theorem ordinary (h : Link s (run x)) : ¬∃n,s n=some true :=
  fun g => h.passive (fun _ _ _ => rfl) (h.detect.mpr g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
