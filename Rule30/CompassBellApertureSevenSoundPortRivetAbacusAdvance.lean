import Rule30.CompassBellApertureSevenSoundPortRivetAbacusCorridor

/-! Every 2,064 ticks the same two-way control is available
656 sites farther west. Either choice of the diagnostic edit
restores full availability at the following admission. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal)
open Ballot

variable {x : Row} {b : Int} {t i j m : Nat} {g : Bool} {p : Data} {w : Word}

theorem arriving (h : Train.Ready x b) (i : Nat) :
    Hot (run x (129*i+100)) (b-41*↑i-82) := by
  have a := Train.recur (y:=run x) (s:=0) h (fun _=>Screen.ordinary _ _ _ _) i
  rw [Nat.zero_add] at a
  rw [run_add]
  exact ⟨_,by rw [show b-41*↑i-82+82=b-41*↑i by omega];exact a,rfl⟩

theorem Hot.next (h : Hot x b) : Hot (run x 2064) (b-656) := by
  obtain ⟨z,a,rfl⟩ := h
  have q := arriving a 16
  rw [show b+82-41*↑(16:Nat)-82=b-656 by omega] at q
  rw [←run_add]
  exact q

theorem Cold.next (h : Cold x b) : Hot (run (flip x b) 2064) (b-656) := by
  have q := arriving (editReady h.field) 11
  rw [show b-123-41*↑(11:Nat)-82=b-656 by omega,←run_add] at q
  exact q

theorem waiting (h : Lower x b 9) (a : Off x b) : Cold (run x 2064) (b-656) := by
  constructor
  · rw [show b-656+656=b by omega]
    exact (clocked h a 2064).phase (by decide)
  have q := advanceOff a 16 2064
  rwa [show b-41*↑(16:Nat)=b-656 by omega] at q

theorem Armed.next (h : Armed x b g) (u : Bool) :
    Armed (run (action x b u) 2064) (b-656) (g ^^ u) := by
  cases g <;> cases u
  · exact waiting h.clock (Cold.off h)
  · exact Cold.next h
  · exact Hot.next h
  exact waiting (flipLower h.clock) (h.signal true)

theorem near (h : Good m) (l : j≤m) : hops m j+16≤13*span m := by
  have := spanBounds h
  unfold hops
  omega

theorem Install.available (h : Install x p w) (v : Good w.length) (l : j≤w.length) :
    Armed (run x (request w.length j)) (place w.length j) (unequal p) := by
  have t := (requestForm v l).1
  have a := near v l
  let k := 13*span w.length-hops w.length j
  have s : Abacus.sender w.length-41*↑k=place w.length j := by
    unfold Abacus.sender k place;omega
  cases q : unequal p with
  | false =>
    have r := h.sender.silent q
    have z := Fork.westward (clocked h.lower r (request w.length j)) (k-16)
    rw [show Abacus.sender w.length-41*↑(k-16:Nat)=place w.length j+656
      by unfold k at *;omega] at z
    refine Cold.mk (z.phase ?_) ?_
    · unfold reach at t
      unfold k
      unfold hops at *
      omega
    rw [←s]
    exact advanceOff r _ _
  | true =>
    have z := arriving (h.load q) (k-6)
    rw [←run_add,show Abacus.sender w.length-164-41*↑(k-6:Nat)-82=place w.length j
      by unfold k at *;omega,
      show 545+(129*(k-6)+100)=request w.length j by unfold reach at t;unfold k;omega] at z
    exact z

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
