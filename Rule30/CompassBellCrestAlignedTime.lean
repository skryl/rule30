import Rule30.CompassBellCrestAlignedSignal

/-!
Use one interval of 286 ticks per input bit for each generation.
The first report lies strictly inside its generation's interval.
Both detectors remain quiet through every earlier ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Pulse (Word)
open Plan (Target)
open Queue.Flare (first)
open Ribbon (trigger)

def stride (w : Word) := 286*max 1 w.length
def elapsed (w : Word) (d : Nat) := stride w*d

theorem positive (w : Word) : 0<stride w := by unfold stride;omega

theorem ordered (w : Word) {j k : Nat} (h : j<k) : elapsed w j<elapsed w k :=
  Nat.mul_lt_mul_of_pos_left h (positive w)

variable {p : Target} {w : Word} {i d : Nat}

theorem lowerBound (a : Fits p) (h : Before p (p.start w) d) (g : High (diagram p w) i) :
    elapsed w d≤286*i := by
  have f : d≤p.prog.size := by
    by_cases u : d≤p.prog.size
    · exact u
    exact False.elim ((beforeDepth p a w _).mpr (fun j l => h j (by omega)) g.member)
  obtain ⟨v,e⟩ := lead p w f
  have m : (lines p w d).length≤i := by
    by_cases b : i<(lines p w d).length
    · have b2 := g.1
      rw [diagram,e,List.getElem?_append_left b] at b2
      exact False.elim ((beforeDepth p a w _).mpr h
        (List.mem_iff_getElem.mpr ⟨i,b,Option.some.inj
          ((List.getElem?_eq_getElem b).symm.trans b2)⟩))
    omega
  have q : 1≤w.length := by
    obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g.1
    rw [layoutSize] at l
    by_cases b : w.length=0
    · rw [b,Nat.zero_mul] at l;omega
    omega
  rw [length] at m
  rw [elapsed,stride,Nat.max_eq_right q,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 286 m

theorem upperBound (a : Fits p) (h : First p (p.start w) d) :
    ∃ i, High (diagram p w) i ∧ 40+286*i<elapsed w (d+1) := by
  have u : true∈lines p w (d+1) := by
    apply Classical.byContradiction
    exact fun e => (beforeDepth p a w _).mp e d (by omega) h.2
  obtain ⟨i,g⟩ := earliest u
  have q := early p a _ h
  obtain ⟨v,e⟩ := lead p w (show d+1≤p.prog.size by omega)
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp g.1
  refine ⟨i,?_,?_⟩
  · rw [diagram,e]
    refine ⟨by rw [List.getElem?_append_left l];exact g.1,?_⟩
    intro j f
    rw [List.getElem?_append_left (by omega)]
    exact g.2 j f
  rw [length] at l
  have b := Nat.mul_le_mul_right (d+1) (Nat.le_max_right 1 w.length)
  rw [elapsed,stride,Nat.mul_assoc];omega

theorem interval (a : Fits p) (h : First p (p.start w) d) :
    ∃ i, High (diagram p w) i ∧
      elapsed w d≤286*i ∧ 40+286*i<elapsed w (d+1) ∧
      Early.First ((code p).row w) 9 (11+286*i) ∧
      first ((code p).row w) (40+286*i) := by
  obtain ⟨i,g,l⟩ := upperBound a h
  refine ⟨i,g,lowerBound a h.1 g,l,?_⟩
  rw [encoded]
  exact signalAt w g

theorem clear (a : Fits p) (h : Before p (p.start w) d)
    (t : Nat) (l : t<elapsed w d) :
    ¬trigger.fires (run ((code p).row w) t) ∧
      ¬Relay.alarm.fires (run ((code p).row w) t) := by
  rw [encoded]
  by_cases u : true∈diagram p w
  · obtain ⟨i,g⟩ := earliest u
    have b := lowerBound a h g
    have q := signalAt w g
    rw [Relay.literal]
    exact ⟨q.1.2 _ (by omega),q.2.2 _ (by omega)⟩
  exact ⟨fun r => (quiet w u).1 ⟨_,r⟩,fun r => (quiet w u).2 ⟨_,r⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
