import Rule30.DoubleTapeReceiverMonitor
import Rule30.DoubleTapeReceiverSelection

/-! The three-cell physical selector drives the single-bit monitor.
Spacing changes the number of idle cycles, without changing the
receiving hardware or supplying a scheduled sequence of commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
set_option Elab.async false

variable {x : Row} {d m : Nat} {a b c : Bool}

theorem Mux.contact (s : Mux x (d+11*m) a b c) (pos : 0<m) : Contact x d := by
  apply Receiver.contact
  intro i hi
  rw [s.1 _ (by unfold port start at *;omega)]
  exact Queue.Flare.same (by unfold port start;omega)

theorem Mux.live (s : Mux x (d+11*m) a b c) (pos : 0<m) :
    Waiting x d (26*m) ∧ sample x d (26*m)=select a b c ∧
    (select a b c=false → ∀ k, sample x d k=false) := by
  have top := s.contact pos
  cases v : select a b c with
  | false =>
    have never (k : Nat) : sample x d k=false :=
      Bool.eq_false_iff.mpr (fun e => s.detector.2 v (top.eventually.mpr ⟨k,e⟩))
    exact ⟨fun r _ => never r,never _,fun _ => never⟩
  | true =>
    obtain ⟨k,h,e⟩ := (top.exact _).mp (s.detector.1 v)
    have eq : k=26*m := by unfold due dueAt at e;omega
    subst k
    exact ⟨h.1,h.2,fun q => (Bool.false_ne_true q.symm).elim⟩

/-- A single source edit changes which of the two remote data bits
is eventually read at the same stationary tap. -/
theorem install.live (upper : Row) (d m : Nat) (a b c : Bool) (pos : 0<m) :
    let x := install upper (d+11*m) a b c
    let y := install upper (d+11*m) a (!b) c
    let j := port (d+11*m)
    x (j+6)=b ∧ y (j+6)=(!b) ∧ (∀ i≠j+6, y i=x i) ∧
    Waiting x d (26*m) ∧ Waiting y d (26*m) ∧
    sample x d (26*m)=select a b c ∧ sample y d (26*m)=select a (!b) c ∧
    (detector.eventually x ↔ select a b c=true) ∧
    (detector.eventually y ↔ select a (!b) c=true) := by
  have p := install.ready upper (d+11*m) a b c
  have q := install.ready upper (d+11*m) a (!b) c
  obtain ⟨u,v,_⟩ := p.live pos
  obtain ⟨w,z,_⟩ := q.live pos
  exact ⟨p.input.2.1,q.input.2.1,install.flip _ _ _ _ _,u,w,v,z,p.eventually,q.eventually⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
