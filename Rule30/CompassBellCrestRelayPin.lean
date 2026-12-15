import Rule30.CompassBellCrestRelaySignal
import Rule30.CompassBellCrestRelayWave

/-!
A single fixed receiving cell at site 12. It is high one tick before
each possible mark. Before any earlier report, its new value controls
the next 18 ticks of the continuously armed detector. The comparison
with a forced pin is a separate orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Queue.Flare.Relay (target Active atStep)
open Pulse (Word)
open Center.Reverse (word)

def listen (k : Nat) := 22+286*k

def Contact (y : Row) (q : Bool) :=
  Base y 9 47 ∧ word y 9 4=8*q.toNat

def force (y : Row) (q : Bool) : Row := fun j => if j=12 then q else y j

variable {x y : Row} {b c q : Bool} {k : Nat}

theorem Contact.raw (h : Contact y q) : y 12=q := by
  have r := Center.word_bit y 9 (show 3<4 by decide)
  rw [h.2] at r
  exact r.symm.trans (by cases q <;> decide)

theorem Contact.replace (h : Contact y q) (r : Bool) : Contact (force y r) r := by
  refine ⟨?_,?_⟩
  · intro i l
    rw [force,if_neg (by omega)]
    exact h.1 i l
  have v := h.2
  rw [word,word,word,word,word] at v ⊢
  have t : y (9+1+1+1)=q := h.raw
  rw [t] at v
  rw [force,force,force,force,if_neg (by decide),if_neg (by decide),
    if_neg (by decide),if_pos (by decide)]
  omega

theorem Contact.dark (h : Contact y true) (j : Nat) (l : j<29) : ¬lit (run y j) := by
  have a : Armed y (site 0) := h
  intro f
  obtain ⟨n,d⟩ := earliest (a.detector.mp ⟨_,f⟩)
  have e : n≠0 := by rintro rfl;exact d.1 a.2
  exact (a.report d).2 j (by unfold flightTime;omega) f

theorem Contact.lit (h : Contact y false) : first y 18 := by
  have a : Wave y (site 0) 0 := by
    rw [Wave,show center (site 0) 0=9 by decide]
    refine ⟨h.1,?_⟩
    have s : ∀ i : Fin 32,i.val%16=0 → (flight 0).testBit i.val=true := by decide +kernel
    exact s ⟨word y 9 5,Center.Reverse.short y 9 5⟩ ((Center.Reverse.crop y 9 4).trans h.2)
  exact a.signal (by decide)

theorem Contact.intervention (h : Contact y q) :
    first (force y false) 18 ∧ ∀ j<29, ¬Queue.Flare.lit (run (force y true) j) :=
  ⟨(h.replace false).lit,(h.replace true).dark⟩

private theorem moved (a : Wave (run x 22) (anchor k) 0) (e : 0<k) :
    run x (listen k-1) 12=true ∧ Contact (run x (listen k)) false := by
  have s := progress (transport a (11*k-1))
  simp only [←run_add,←Nat.add_assoc] at s
  rw [show 22+26*(11*k-1)+25=listen k-1 by unfold listen;omega,
    show 22+26*(11*k-1)+26=listen k by unfold listen;omega,
    show anchor k-13*↑(11*k-1:Nat)-13=9 by rw [(interval _).1];omega] at s
  have w := s.2.2
  rw [Wave,show center 9 0=9 by decide] at w
  exact ⟨s.1,w.1,s.2.1⟩

theorem Cell.transmit (h : Cell x (anchor k) b c) (f : (b || !c)=true) (e : 0<k) :
    run x (listen k-1) 12=true ∧ Contact (run x (listen k)) false :=
  moved (h.armed.start (h.onset f)) e

theorem waiting (a : Armed x (site 0)) (k : Nat)
    (q : ∀ j≤listen k+18,¬lit (run x j)) :
    run x (listen k-1) 12=true ∧ Contact (run x (listen k)) true := by
  let m := 2+26*k
  have e : listen k=11*m := by unfold listen m;omega
  have f (i : Nat) (l : i≤m) : ¬release x (site 0) i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro y
      have z : onset x (site 0) i := ⟨y,fun j d => ih j d (by omega)⟩
      exact q _ (by unfold flightTime;omega) (a.report z).1
  refine ⟨?_,by rw [e];exact a.hold f⟩
  have p := (a.before.mp f) (m-1) (by unfold m;omega)
  rw [show listen k-1=11*(m-1)+10 by unfold m at *;omega,←Bool.not_eq_false]
  exact fun v => p (.inl v)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
