import Rule30.CompassBellShoreDispatch
import Rule30.CompassBellShorePrefix
import Rule30.CompassBellExample

/-!
A one-site receiver for Bell records and the cost of supplying
their schedule. The ordinary four-entry example uses the second
command's appended bit. Its carrier row already contains the
corresponding record at the start of this experiment.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Ruler (frame)
open Plan (Target)
open Pulse (Word)

theorem Entry.reference (a : Entry) :
    frame wall (age a.stamp+1) 226=true ↔ a.hot := by
  have h : Ready wall a.stamp := fun _ _ => rfl
  rw [h.gate a.allowed a.positive,h.received a.allowed,Bool.and_eq_true,
    decide_eq_true_eq,←a.active]
  exact ⟨And.left,fun e => ⟨e,by rw [low e];rfl⟩⟩

theorem Entry.addressed (a : Entry) {x : Row} (h : Ready x a.stamp)
    (b : x a.pin=a.head) :
    frame x (age a.stamp) 228=a.head := by
  have v : line wall a.stamp (age a.stamp)=wall a.pin := by
    rw [line,west,pin]
    exact repeat_at (by unfold age;omega)
  have q : frame x (age a.stamp) 228=line x a.stamp (age a.stamp) := by
    rw [frame,line,Carrier.ray]
    congr 1
    unfold port
    omega
  rw [q]
  by_cases d : 13 ∣ a.stamp
  · have r := h.signed d (age a.stamp)
    rw [v,Entry.pin,low d,Bool.xor_false] at r
    exact r.trans b
  rw [h.same a.allowed d (by have l := a.positive; unfold age;omega),v]
  by_cases eq : a.head=wall a.pin
  · exact eq.symm
  exact False.elim (d (a.active.mpr (a.changes.mp eq)))

theorem first_command (p : Target) (z : Nat) (w : Word) (n : Nat)
    (h : p.marked (state p w n)) (prior : ∀ m<n, ¬p.marked (state p w m)) :
    let a := command p z w n
    Ready (cell p z w) a.stamp ∧
    frame (cell p z w) (age a.stamp) 228=true ∧
    frame (cell p z w) (age a.stamp+1) 226=false ∧
    Heard (cell p z w) a.receipt ∧ ∀ t<a.receipt, ¬Heard (cell p z w) t := by
  let a := command p z w n
  have e : history p z w a :=
    ⟨n,rfl,fun m l c => prior m l ((mark p z w m).mp c)⟩
  have v : a.hot := (mark p z w n).mpr h
  have f : First (history p z w) a := by
    refine ⟨e,v,?_⟩
    intro b r d
    rw [unique p z w e r v d]
    exact Nat.le_refl _
  have l := answers p z w
  have r := l.ready f
  have b := l.1 a e
  have g : a.head=true := a.literal.mpr (.inl (Nat.mod_eq_zero_of_dvd (a.active.mpr v)))
  refine ⟨r,(a.addressed r b).trans g,?_,l.arrival f⟩
  apply Bool.eq_false_iff.mpr
  intro u
  change frame (cell p z w) (age a.stamp+1) 226=true at u
  rw [(a.transmitted r).1,(a.transmitted r).2.1,b,g] at u
  simp at u

theorem generated :
    cell four 0 [true] 30085348=true ∧ wall 30085348=false ∧
    frame (cell four 0 [true]) 15042560 228=true ∧
    frame (cell four 0 [true]) 15042561 226=false ∧
    Heard (cell four 0 [true]) 30085346 ∧
    ∀ t<30085346, ¬Heard (cell four 0 [true]) t := by
  have u := first_command four 0 [true] 1 ⟨rfl,rfl⟩ (by
    intro m lo
    rw [show m=0 by omega]
    exact fun a => (by decide : Bell.phase four 0≠four.mark) a.1)
  have a : history four 0 [true] (command four 0 [true] 1) := by
    refine ⟨1,rfl,?_⟩
    intro m lo
    rw [show m=0 by omega]
    exact fun v => (by decide : Bell.phase four 0≠four.mark) v.1
  have b := (answers four 0 [true]).1 _ a
  exact ⟨b,by decide +kernel,u.2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
