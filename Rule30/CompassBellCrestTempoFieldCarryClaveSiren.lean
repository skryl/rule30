import Rule30.CompassBellCrestTempoFieldCarryClaveIntervene

/-! Siren's runtime append, first head 11, first literal 0110 on the unedited receiver and first site-twenty-four loss. This theorem is for the fixed growing source, with its own sparse or guarded installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {r : Nat → Row} {w : Word} {i j t : Nat}

theorem packetAt (h : Earlier w j) :
    (Siren.after (compiled w) (start w j+32)).tape.take 4=[false,symbol w j,symbol w j,false] := by
  obtain ⟨z,e⟩ := window h
  rw [frame,List.append_assoc] at e
  obtain ⟨_,q⟩ := pass _ _ _ e
  rw [show (Siren.encode (command false)).length=32 by rfl] at q
  rw [Siren.add]
  rw [q];rfl

theorem Driven.packet (g : Driven r w) (h : Earlier w j) :
    let u := (Siren.after (compiled w) (start w j+32)).tape.take 4
    u=[false,Clave.selector r (tick j),operand r (tick j),false] ∧
      (u=Siren.flag ↔ diagonal r (stamp j)=Siren.flag) ∧
      (u=Siren.flag ↔ beatLost r (received j)) := by
  dsimp only
  obtain ⟨_,a,b⟩ := g.final h
  rw [packetAt h,operand,Clave.selector,a,b,(g.carries h).word,(g.carries h).signal]
  cases symbol w j <;> decide

theorem frontAt (w : Word) (j : Nat) :
    arrives (compiled w) (contact w j) ↔ First w j := by
  rw [exactDate]
  constructor
  · rintro ⟨i,l,q⟩
    have : j=i := by unfold contact start turn at l;omega
    rwa [this]
  exact fun q => ⟨j,rfl,q⟩

theorem Driven.firstMarker (g : Driven r w) (j : Nat) :
    arrives (compiled w) (contact w j) ↔ FirstFlag r (stamp j) := by
  rw [frontAt,g.stream.flag]
  constructor
  · exact fun q => ⟨j,rfl,q⟩
  rintro ⟨i,l,q⟩
  have : j=i := by unfold stamp tick at l;omega
  rw [this];exact q

theorem Driven.route (g : Driven r w) (t : Nat) :
    firstBeat r t ↔ ∃j,t=received j ∧ arrives (compiled w) (contact w j) := by
  simp only [g.stream.beat,frontAt]
  rfl

theorem Driven.append (g : Driven r w) (j : Nat) :
    firstBeat r (received j) ↔
      Siren.First target (CTS.initial target.prog (input w)) (event w j) := by
  rw [received,←g.stream.receiver,←g.firstMarker,frontAt]
  constructor
  · exact firstSource
  intro q
  exact (firstMark _ _).mpr ⟨(marking _).mp q.1,fun _ l a => q.2 _ l ((marking _).mpr a)⟩

theorem Driven.unbounded (g : Driven r w) :
    (∃t,beatLost r t) ↔
    ∀n,∃t≥4*n, ∃ u : Word,
      (Siren.after (compiled w) t).tape=(List.replicate (2^n) Siren.flag).flatten++u := by
  rw [compiled,←Siren.unbounded]
  constructor
  · intro p
    obtain ⟨t,q⟩ := least p
    obtain ⟨j,rfl,_⟩ := (g.route _).mp q
    exact ⟨_,((g.append j).mp q).1⟩
  rintro ⟨i,h⟩
  obtain ⟨j,_,a⟩ := (occurrence w i).mp ((marking _).mp h)
  exact g.stream.reach.mp ⟨j,a⟩

theorem Driven.exact (g : Driven r w) :
    (∃t,Siren.alarm (Siren.after (compiled w) t).tape=true) ↔ ∃t,beatLost r t := by
  rw [compiled,←Siren.detects,g.unbounded]
  exact Siren.unbounded _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
