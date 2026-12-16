import Rule30.CompassBellApertureSevenSoundPortRivetTallyLock

/-! Every command from the initial state to first emptiness
or forever on the continuing orbits. After the seventh command
three local displays repeat every thirteen ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

variable {x : Row} {d : Int} {m : Bool} {p : Data}

theorem Contact.lap (h : Contact x d m false) (j : Nat) :
    run x (13*j) (d+4)=true ∧
      slot (run x (13*j+4) d) (run x (13*j+4) (d-1))=[true] ∧
      [run x (13*j+8) (d+1),run x (13*j+8) (d+2)]=[false,true] := by
  refine ⟨?_,?_,?_⟩
  · cases j with
    | zero => exact h.bits.2.2.2
    | succ j =>
      obtain ⟨_,z,k,r⟩ := h.holds (13*(j+1)) (by omega)
      rw [show (8+13*(j+1))%13=8 by omega] at k
      have s : ∀u∈safe 8,u.testBit 3=true := by decide +kernel
      rw [show d+4=d+1+↑(3:Nat) by omega]
      exact (r 3 (by decide)).symm.trans (s z k)
  · have lower : Lower (run x (13*j+4)) d 12 := by
      cases j with
      | zero => exact (h.quiet.1.1 4 (by decide)).1
      | succ j => exact (h.holds _ (by omega)).1.phase (by omega)
    have a : run x (13*j+4) d=true := lower.current
    have b : run x (13*j+4) (d-1)=true := lower 1
    rw [a,b];rfl
  obtain ⟨_,z,k,r⟩ := h.holds (13*j+8) (by omega)
  rw [show (8+(13*j+8))%13=3 by omega] at k
  have s : ∀u∈safe 3,u.testBit 0=false ∧ u.testBit 1=true := by decide +kernel
  have a : run x (13*j+8) (d+1)=false := by
    simpa using (r 0 (by decide)).symm.trans (s z k).1
  rw [a,show d+2=d+1+↑(1:Nat) by omega,←r 1 (by decide),(s z k).2]

theorem Start.contact (h : Start x d p) :
    trace x d 8 26 ∧ Contact (run x 26) d (unequal p) (unequal p) := by
  obtain ⟨a,b⟩ := h.control.contact
  rw [←run_add] at b
  exact ⟨joinTrace h.receives a (by decide),b⟩

theorem Start.loop (h : Start x d p) (v : unequal p=false) (j : Nat) :
    view x d (turn j)=[true] ∧ view x d (turn j+1)=[true] ∧
      view x d (turn j+2)=[false,true] := by
  have u := h.contact.2
  rw [v] at u
  obtain ⟨a,b,c⟩ := u.lap j
  obtain ⟨r,s,t⟩ := views x d j
  simp only [r,s,t,date,Nat.add_assoc,run_add x 26]
  exact ⟨by rw [a],b,c⟩

theorem Start.aligned (h : Start x d p) : Aligned x d p := by
  intro k l
  by_cases a : k<6
  · exact h.early a
  by_cases b : k=6
  · rw [b];exact h.sixth
  by_cases c : k=7
  · rw [c,generated]
    exact congrArg (fun z=>[z]) h.contact.2.bits.2.2.2
  cases e : unequal p with
  | true =>
    have h8 : k≤8 := l.resolve_right (by simp [e])
    rw [show k=8 by omega]
    change view x d (turn 0+1)=(current p 8).tape
    have u := h.contact.2.beat.1
    rw [e,←run_add] at u
    rw [(views x d 0).2.1,show date 0+4=26+4 by decide,u]
    exact Eq.symm (terminal e).1
  | false =>
    let j := (k-7)/3
    obtain ⟨r,s,t⟩ := h.loop e j
    obtain ⟨u,v,w⟩ := cycle e j
    have f : k=turn j ∨ k=turn j+1 ∨ k=turn j+2 := by unfold turn j;omega
    rcases f with y|y|y
    · rw [y,r,u]
    · rw [y,s,v]
    rw [y,t,w]

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
