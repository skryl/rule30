import Rule30.WatchHeadCanalTwinGateRailLock

/-! The two samples on the active line lie at relative times 37
and 50 or 50 and 63. A single change at any of these three times
blocks all packets from two stations west onward. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
open Packet Plan.Packed
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def flip (x : Row) (b : Int) : Row := fun i =>
  if i=b-21 then !x i else x i

variable {x : Row} {b : Int} {t n z : Nat}

theorem under (h : Lower x (b-41) t) : Lower (flip x b) (b-41) t := by
  intro i; rw [flip,if_neg (by omega),h]

theorem changed (h : Has x (b-41+1) n z) :
    Has (flip x b) (b-41+1) n (z ^^^ 2^19) := by
  intro i l
  rw [flip,Nat.testBit_xor,Nat.testBit_two_pow,←h i l]
  by_cases e : i=19
  · subst i;rw [if_pos (by omega)];simp
  rw [if_neg (by omega)]
  simp [e,Ne.symm e]

theorem nextOff (h : Off x (b-41)) : Off x (b-82) := by
  intro j i
  rw [show b-82-41*↑j=b-41-41*↑(j+1:Nat) by omega]
  exact h (j+1) i

theorem Carry.before (h : Carry x b) : Off (flip (run x 37) b) (b-82) := by
  have k : (stage 37).width=beforeStart.width ∧ ∀v∈(stage 37).free,
      v∈beforeStart.free ∧ beforeStart.val v=((stage 37).val v ^^^ 2^19) :=
    by decide +kernel
  obtain ⟨g,v,l,u⟩ := h.frame (t:=37) (by decide)
  refine nextOff (blocked (under g) ⟨v,(k.2 v l).1,?_⟩ beforeClosed)
  rw [(k.2 v l).2,←k.1];exact changed u

theorem Carry.past (h : Carry x b) : Off (flip (run x 63) b) (b-82) := by
  have k : (stage 63).width=pastStart.width ∧ ∀v∈(stage 63).free,
      v∈pastStart.free ∧ pastStart.val v=((stage 63).val v ^^^ 2^19) :=
    by decide +kernel
  obtain ⟨g,v,l,u⟩ := h.frame (t:=63) (by decide)
  refine nextOff (blocked (under g) ⟨v,(k.2 v l).1,?_⟩ pastClosed)
  rw [(k.2 v l).2,←k.1];exact changed u

theorem Carry.atPulse (h : Carry x b) : Off (flip (run x 50) b) (b-82) := by
  have k : 41+(stage 50).width=matchTimeStart.width ∧ ∀v∈(stage 50).free,
      v∈matchTimeStart.free ∧
      matchTimeStart.val v=join 1 41 lead ((stage 50).val v ^^^ 2^19) :=
    by decide +kernel
  obtain ⟨g,v,l,u⟩ := h.frame (t:=50) (by decide)
  have f : Has (flip (run x 50) b) (b-82+1) 41 lead := by
    have r : ∀i : Fin 41,lead.testBit i.val=ground 62 (40-i.val) := by decide +kernel
    intro i e
    rw [show b-82+1+↑i=b-41-↑(40-i:Nat) by omega,under g]
    exact r ⟨_,e⟩
  have r := (under g).west
  rw [show b-41-41=b-82 by omega] at r
  refine blocked r ⟨v,(k.2 v l).1,?_⟩ matchClosed
  rw [(k.2 v l).2,←k.1]
  apply f.append
  rw [show b-82+1+↑(41:Nat)=b-41+1 by omega]
  exact changed u

theorem Carry.stops (h : Carry x b) (e : t=37 ∨ t=50 ∨ t=63) :
    Off (flip (run x t) b) (b-82) := by
  rcases e with rfl|rfl|rfl
  · exact h.before
  · exact h.atPulse
  exact h.past

theorem injected (h : Lower x b 9) :
    trace (flip x b) (b-41) 10 79 ∧ Pulse (run (flip x b) 79) (b-41) := by
  have a : Has x (b-41+1) 41 face := by
    have c : ∀i : Fin 41,face.testBit i.val=ground 9 (40-i.val) := by decide +kernel
    intro i l
    rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h]
    exact c ⟨_,l⟩
  have z : absentStart.holds (flip x b) (b-41) := ⟨56,by decide,changed a⟩
  have p := verified (under h.west) z absentPulse.1
  rw [absentPulse.2] at p
  exact ⟨p.1,p.1.2.phase (by decide),p.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Rail
