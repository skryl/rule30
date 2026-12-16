import Rule30.TagRelayApexSirenRead
import Rule30.TagRelayApexSirenRetry

/-! A closed relation between the original marked cyclic tag system
and an unclocked detector. The criterion also holds under arbitrary
losses of actual first ones of 0110. -/
namespace Rule30.TagRelay.Apex.Siren
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Siren (after flag)
open Rule30.Packet (Has)

namespace Source
open Rotor.Front.Pair.Compass.Siren renaming alarm → found

def seen (i : Nibble) (j : Nat) :=
  machine.marked (after (CTS.initial machine.prog (input i)) j)

def halts (i : Nibble) := Halts CTS.next machine.marked (CTS.initial machine.prog (input i))

variable {i : Nibble} {c : Config}

theorem Holds.detect (h : Holds i c) : found c.tape=true ↔ move i=5 := by
  cases h with
  | endAt _ e => rw [e];decide +kernel
  | flags j n =>
    exact iff_of_true (by rfl) (by decide +kernel)
  | _ => decide +kernel

/-- Having seen a mark is equivalent to a flag reaching the physical
receiver one block after the actual source tape contains the delimiter. -/
theorem transfer (h : i∈seeds) (n : Nat) :
    position i (n+1)=5 ↔ ∃m,m<n ∧ seen i m := by
  rw [Siren.next,←(invariant h n).detect,current,Rotor.Front.Pair.Compass.Siren.onset]
  apply exists_congr
  intro m
  rw [show 4*m<4*n ↔ m<n by omega]
  rfl

theorem halt_iff (h : i∈seeds) : halts i ↔ i=Siren.start := by
  constructor
  · rintro ⟨m,l⟩
    have a := (transfer h (m+1)).mpr ⟨m,by omega,l⟩
    apply Classical.byContradiction
    intro e
    have subset : ∀j : Nibble,j∈seeds → j≠Siren.start → j∈[ordinary,pause,zero,empty] :=
      by decide +kernel
    exact quiet i (subset i h e) (m+1+1) a
  rintro rfl
  exact ⟨1,marked.1⟩

end Source

variable {x : Row} {i : Nibble}

theorem report (g : Prepared x i) (h : i∈Source.seeds) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*(n+1)+2109 ∧ ∃m,m<n ∧ Source.seen i m := by
  rw [alarm g]
  constructor
  · rintro ⟨_|n,rfl,b⟩
    · have q : ∀j : Nibble,j∈Source.seeds → j≠5 := by decide +kernel
      exact False.elim (q _ h b)
    exact ⟨n,rfl,(Source.transfer h n).mp b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨n+1,rfl,(Source.transfer h n).mpr b⟩

theorem detects (g : Prepared x i) (h : i∈Source.seeds) (dense : Bool) :
    (∃t,Beacon.found false dense x t) ↔ Source.halts i := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨_,_,m,_,b⟩ := (report g h dense t).mp a
    exact ⟨m,b⟩
  rintro ⟨m,b⟩
  exact ⟨_,(report g h dense _).mpr ⟨m+1,rfl,m,by omega,b⟩⟩

theorem intermittent (g : Prepared x i) (h : i∈Source.seeds) (e : Drop.Faults)
    (dense : Bool) (t : Nat) :
    Drop.test dense (Drop.trial x e) t ↔
      ∃n,t=visit*(n+1)+2109 ∧ e (n+1)=false ∧ ∃m,m<n ∧ Source.seen i m := by
  rw [Drop.detected g]
  constructor
  · rintro ⟨_|n,rfl,b,d⟩
    · have q : ∀j : Nibble,j∈Source.seeds → j≠5 := by decide +kernel
      exact False.elim (q _ h b)
    exact ⟨n,rfl,d,(Source.transfer h n).mp b⟩
  rintro ⟨n,rfl,d,b⟩
  exact ⟨n+1,rfl,(Source.transfer h n).mpr b,d⟩

def Recovers (e : Drop.Faults) := ∀m,∃n,m<n ∧ e (n+1)=false

theorem retry (g : Prepared x i) (h : i∈Source.seeds) (e : Drop.Faults) (r : Recovers e)
    (dense : Bool) :
    (∃t,Drop.test dense (Drop.trial x e) t) ↔ Source.halts i := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨_,_,_,m,_,b⟩ := (intermittent g h e dense t).mp a
    exact ⟨m,b⟩
  rintro ⟨m,b⟩
  obtain ⟨n,l,d⟩ := r m
  exact ⟨_,(intermittent g h e dense _).mpr ⟨n,rfl,d,m,l,b⟩⟩

theorem physical : ∃e : Encoding,∀i : Nibble,i∈Source.seeds →
    (∀n,Has (run (e.row (Source.input i)) (visit*n+2066)) (-877) 4
      (if (Source.current i n).tape.take 4=flag then 6 else 0)) ∧
    (∀dense,(∃t,Beacon.found false dense (e.row (Source.input i)) t) ↔ Source.halts i) ∧
    (∀b,Recovers b → ∀dense,
      (∃t,Drop.test dense (Drop.trial (e.row (Source.input i)) b) t) ↔ Source.halts i) := by
  obtain ⟨e,h⟩ := encoding
  exact ⟨e,fun i u => ⟨delivered (h i u) u,detects (h i u) u,retry (h i u) u⟩⟩

end Rule30.TagRelay.Apex.Siren
