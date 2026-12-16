import Rule30.CopperGuardSolo

/-!
Trial arming can be late by at least six ticks per packet.
Throughout this tolerance the physical site stays fixed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Queue (panel)
open Copper (site)

theorem later {z : Nat → Bool} (u : Nat) (h : ∀ i<u, z i=false) :
    Single (fun i => z (u+i)) ↔ Single z := by
  constructor
  · rintro ⟨k,b,g⟩
    refine ⟨u+k,?_,?_⟩
    · intro i l
      by_cases d : i<u
      · exact h i d
      simpa [Nat.add_sub_of_le (Nat.le_of_not_gt d)] using b (i-u) (by omega)
    simpa only [Six,Nat.add_assoc] using g
  rintro ⟨k,b,g⟩
  have l : u≤k := by
    by_cases d : k<u
    · have := h _ d;rw [g.1] at this;contradiction
    omega
  refine ⟨k-u,fun i v => b _ (by omega),?_⟩
  simpa only [Six,←Nat.add_assoc,Nat.add_sub_of_le l] using g

theorem flexible (p : Target) (w : Word) {m t : Nat}
    (h : At p w (4*m) t) (n : Nat) (u : Nat) (l : u≤6*m) :
    Single (fun i => reading p w m t n (u+i)) ↔ Solo p w m t n := by
  obtain ⟨_,v,e⟩ := packets p w m
  let q := panel (target p).prog
  let j := 12*m+1
  have b : (Siren.after (start p w) (4*m)).tape=render v := by rw [e];rfl
  have k : q.clear j (Ruler.frame (input p w) (startTime p m t n))=true := by
    rw [startTime,Ruler.add,atPacket p w h,b];exact (readout q _ _ _).1
  apply later
  intro i d
  rw [reading,run_add,center,Int.add_right_comm,←shiftRun]
  change run _ i (site q j+2)=false
  apply blankCone
  intro s a c
  have g : 12*m+4≤q.distance j := room q (12*m)
  have := (q.geometry j).2.1
  unfold site at a c
  exact ((q.blank ..).mp k).2 s (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
