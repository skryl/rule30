import Rule30.CompassBellApertureSevenSoundPortRivetTallyContact

/-! A successful test drops the high. Every other branch
enters a permanent lock five ticks after the test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

variable {x : Row} {d : Int} {m g : Bool} {k p r t : Nat}

theorem joinTrace (a : trace x d p k) (b : trace (run x k) d r t) (e : (p+k)%13=r%13) :
    trace x d p (k+t) := by
  refine ⟨?_,?_⟩
  · intro i l
    by_cases u : i<k
    · exact a.1 _ u
    obtain ⟨s,rfl⟩ : ∃s : Nat,i=k+s := ⟨i-k,by omega⟩
    rw [run_add]
    obtain ⟨v,w⟩ := b.1 s (by omega)
    exact ⟨v.phase (by omega),w⟩
  rw [run_add]
  exact b.2.phase (by omega)

theorem center (h : Lower (near x d) 0 t) : Lower x d t := by
  intro i
  rw [show d-↑i=d+(0-↑i) by omega]
  exact h i

theorem direct (h : trace (near x d) 0 p k) : trace x d p k := by
  refine ⟨?_,?_⟩
  · intro i l
    obtain ⟨u,v⟩ := h.1 i l
    rw [nearRun] at u v
    exact ⟨center u,by simpa [hit,near] using v⟩
  have e := h.2
  rw [nearRun] at e
  exact center e

theorem Contact.beat (h : Contact x d m g) :
    run x 4 d=(!g) ∧ run x 4 (d-1)=true := by
  obtain ⟨u,v⟩ := h.localReady
  have e := u.report
  have a := e.out
  have b := e.marker
  simp only [v,nearRun,near,Int.add_zero] at a
  simp [Reef.gate,nearRun,near] at b
  exact ⟨a,b.2⟩

theorem Contact.quiet (h : Contact x d m false) :
    trace x d 8 13 ∧ Locked (run x 5) d 13 := by
  obtain ⟨u,v⟩ := h.localReady
  have e := direct (u.next v).1
  refine ⟨e,(e.1 5 (by decide)).1,if m then 1116 else 92,by cases m <;> decide,?_⟩
  have a : Has x (d-4) 5 0x13 := by
    have check : ∀i : Fin 5,(0x13:Nat).testBit i.val=ground 8 (4-i.val) := by decide +kernel
    intro i l
    rw [show d-4+i=d-↑(4-i:Nat) by omega,h.lower]
    exact check ⟨i,l⟩
  have b : Has x (d-4+↑(5:Nat)) 20 (word m false) := by
    rw [show d-4+↑(5:Nat)=d+1 by omega]
    exact h.code
  have y := (a.append b).after (m:=11) 5 (by decide)
  rw [show d-4+↑(5:Nat)=d+1 by omega] at y
  exact y.replace (by decide) (by cases m <;> decide +kernel)

theorem lockForward (h : Locked x d p) (i : Nat) : Locked (run x i) d (p+i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.step.2

theorem Contact.holds (h : Contact x d m false) (i : Nat) (l : 5≤i) :
    Locked (run x i) d (8+i) := by
  obtain ⟨s,rfl⟩ : ∃s : Nat,i=5+s := ⟨i-5,by omega⟩
  rw [run_add,←Nat.add_assoc]
  exact lockForward h.quiet.2 _

theorem Contact.off (h : Contact x d m false) : Off x d := by
  exact h.quiet.1.off (h.holds _ (by decide)).forever

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
