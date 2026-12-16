import Rule30.TrackPairReadControlKey

/-! Pointwise equality of the entire one-cell observation streams on
Rule 30 and on a simple right shift. The encoder and the path are identical. -/
namespace Rule30.TrackPairRead.Control
open Rotor.Front.Pair.Compass
open Queue (panel body stop)
open Pulse (Word)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 2100000

def ray (p : CTS.Program) (u : Nat) :=
  match proposal p (rank u) with
  | none => stop p+1
  | some a => site p a

def offset (p : CTS.Program) (t : Nat) :=
  if t%stride p=0 then ray p (t/stride p) else stop p+1

def path (p : CTS.Program) (t : Nat) := offset p t+t
def seen (p : CTS.Program) (w : Word) (t : Nat) := run ((code p).row w) t (path p t)

theorem beyond (p : CTS.Program) (w : Word) (t : Nat) :
    run ((code p).row w) t (stop p+1+t)=false := by
  rw [sameOrbit]
  have a : ∀i>stop p,((Queue.code p).row w) i=false := by
    intro i l
    rw [Queue.encoded]
    exact Queue.outside p w i (.inr l)
  rw [show stop p+1+↑t+↑(dist p (body w))=stop p+1+↑(dist p (body w))+↑t by omega]
  exact (Pulse.dark a t).2 _ (by omega)

theorem recurrence (p : CTS.Program) (w : Word) (u : Nat) {a : Nat}
    (d : dist p a≤rank u) :
    run ((code p).row w) (stride p*u) (site p a+↑(stride p*u))=
    (code p).row w (site p a) := by
  let j := site p a+↑(dist p (body w))
  have k : (panel p).tap (rank u)<j := by
    have b := Serial.deep (panel p) (rank u)
    have v : (panel p).source=(-2:Int) := by rfl
    unfold j site stop
    omega
  rw [sameOrbit,moved,Queue.Flare.Mill.slide]
  rw [show site p a+↑(stride p*u)+↑(dist p (body w))=j+↑(stride p*u) by unfold j;omega]
  change (panel p).after ((Queue.code p).row w) u j=((Queue.code p).row w) j
  obtain ⟨k',f⟩ := divides u
  rw [Queue.encoded,Queue.install,Queue.Panel.deck,(panel p).clock,f]
  exact (panel p).periodic _ _ _ _ k

theorem same (p : CTS.Program) (w : Word) (t : Nat) :
    seen p w t=drift ((code p).row w) t (path p t) := by
  rw [drift,seen,path,Int.add_sub_cancel,offset]
  have b : run ((code p).row w) t (stop p+1+t)=(code p).row w (stop p+1) := by
    rw [beyond]
    simpa [run] using (beyond p w 0).symm
  split
  · rename_i h
    have e := Nat.div_add_mod t (stride p)
    rw [h,Nat.add_zero] at e
    rw [ray]
    split
    · exact b
    rename_i a f
    have y := recurrence p w _ (bounded f)
    rw [e] at y
    exact y
  exact b

theorem event (p : CTS.Program) (w : Word) (t : Nat) :
    seen p w t=true ↔ t%stride p=0 ∧ proposal p (rank (t/stride p))=some (body w) := by
  rw [same,drift,path,Int.add_sub_cancel,offset]
  have b : (code p).row w (stop p+1)=false := by simpa [run] using beyond p w 0
  split
  · rename_i h
    rw [ray]
    split
    · rename_i g
      rw [b]
      simp [g]
    rename_i a g
    simp only [selected,h,true_and,g,Option.some.injEq]
    exact eq_comm
  rename_i h
  simp [h,b]

end Rule30.TrackPairRead.Control
