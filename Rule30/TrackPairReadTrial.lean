import Rule30.TrackPairReadOff
import Rule30.TrackPairReadAlgebra
import Rule30.TrackPairReadWord
import Rule30.CompassQueueEncoding

/-! Every proposed word gives a pair of observation dates, computed
independently of the input. In particular no command date needs to
be trusted by the physical trial. -/
namespace Rule30.TrackPairRead
open Rotor.Front.Pair.Compass
open Queue (body panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def delay (h v : Word) :=
  height h.length - (body h+1) + height (h.length-v.length)*body v

theorem sample (p : CTS.Program) (w h v : Word) (l : v.length≤h.length) :
    observe (panel p) ((panel p).after ((Queue.code p).row w) (delay h v)) (3*h.length)=
      (true,false) ↔ h=w++v := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,Queue.formula,Nat.pow_zero,Nat.one_mul,
    (panel p).clock,arbitrary]
  have b : body h<height h.length := Queue.bounded h
  constructor
  · rintro ⟨k,e⟩
    apply align (h.length-v.length) k w v h (by omega)
    change body w+1+delay h v=height h.length*(8*k+1) at e
    rw [delay,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm _ 8,←up] at e
    omega
  · intro g
    refine ⟨0,?_⟩
    change body w+1+delay h v=height h.length*1
    have u : h.length-v.length=w.length := by simp [g]
    have e : body h=body w+height w.length*body v := g ▸ Queue.append w v
    rw [delay,u,Nat.mul_one]
    omega

def written (p : CTS.Program) (h : Word) := emits p ⟨0,p.positive⟩ h

def trial (p : CTS.Program) (x : Row) (h : Word) : Prop :=
  (written p h).length≤h.length ∧
  observe (panel p) ((panel p).after x (delay h (written p h))) (3*h.length)=(true,false)

theorem verified (p : CTS.Program) (w h : Word) :
    trial p ((Queue.code p).row w) h ↔ fits (CTS.initial p w) h := by
  change _ ↔ h=w++written p h
  constructor
  · exact fun e => (sample p w h _ e.1).mp e.2
  intro g
  have z := congrArg List.length g
  rw [List.length_append] at z
  have u : (written p h).length≤h.length := by omega
  exact ⟨u,(sample p w h _ u).mpr g⟩

theorem result (p : CTS.Program) (w : Word) :
    (∃h,trial p ((Queue.code p).row w) h) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simp only [verified,stopWord]

theorem bound (p : CTS.Program) (w : Word) (n : Nat) :
    (∃h : Word,h.length≤n ∧ trial p ((Queue.code p).row w) h) ↔
      ∃k,k≤n ∧ CTS.halted (iterateSource CTS.next (CTS.initial p w) k) := by
  simp only [verified]
  constructor
  · rintro ⟨h,l,f⟩
    obtain ⟨k,g,e⟩ := sound _ _ f
    exact ⟨k,Nat.le_trans g l,e⟩
  rintro ⟨k,l,e⟩
  obtain ⟨h,g,f⟩ := solution _ _ e
  exact ⟨h,Nat.le_trans g l,f⟩

end Rule30.TrackPairRead
