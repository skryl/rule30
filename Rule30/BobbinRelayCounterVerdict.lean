import Rule30.BobbinRelayCounterSwitch

/-!
At the last installed instruction the redirect controls every
future detector tick. The detector cannot see a spurious result
during the short interval from the edit to the next return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (history)
open Two.Ray (Table State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Loaded)
set_option Elab.async false

variable {m j u : Nat} {p : Table m} {s t : State m}

theorem closing (p : Table m) (s : State m) (j : Nat) (b : Bool) :
    Loaded (run (override (board p s j) s.pc j b) 10075)
      (tail s.pc (readout p s) j) (Pages.store (!b) false) := by
  have g := loaded p s j
  rw [program] at g
  have z := spinning p s j (c:=[]) (x:=board p s j) (by rw [List.append_nil];exact g)
  rw [List.append_nil] at z
  exact Pages.Switch.resume z b

private theorem early {x : Row} {b : Bool} {ms : Serial.Codebook}
    (g : Loaded (run x 10075) ms (Pages.store (!b) false)) (l : u<10075) : ¬found x u := by
  intro h
  let d := 11040-u
  have e : u+d=10075+965 := by unfold d;omega
  apply conflict (label (Pages.store (!b) false)) (d:=d) (by unfold d;omega)
  · intro j
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add,g.beat _ (.inl (by omega))]
  intro _
  rw [←h _ (by unfold d;omega),show u+(d-63)=10075+902 by unfold d;omega,run_add]
  exact g.blank

theorem quietTail (p : Table m) (s : State m) (j : Nat) (b : Bool) (k : Nat)
    (l : k<(tail s.pc (readout p s) j).length) :
    Serial.value (tail s.pc (readout p s) j) (Pages.store (!b) false) k≠4 := by
  rw [tail,atLeft (by rw [tail,List.length_append,List.length_singleton] at l;omega)]
  cases k with
  | zero => change Pages.store (!b) false≠4;cases b <;> decide
  | succ k =>
    change Serial.value (scan s.pc (readout p s) (proposals s.pc j))
      (intake (Pages.store (!b) false)) k≠4
    rw [enter]
    exact silent (safe _ _ _) (by cases b <;> decide) k

theorem verdict (p : Table m) (s t : State m) (q : s.pc=t.pc)
    (same : history p s j=history p t j) (f : LastFree p t j) (u : Nat) :
    detector.fires (run
      (override (board p s (j+1)) s.pc (j+1) (before p t (j+1)).bit) u)
      ↔ u=after s.pc (j+1)+965 ∧ stopped p (iterateSource (Two.step p) t (j+1)) := by
  have g := closing p s (j+1) (before p t (j+1)).bit
  by_cases a : u<10075
  · exact iff_of_false (fun v => early g a (confirmed v)) (fun h => by
      have b := h.1;unfold after at b;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 10075≤u by omega)
  rw [run_add,g.ends (quietTail _ _ _ _),←tail_length,anchor,after]
  simp only [tail,join,eval,
    enter,replacement p s t q same f,answer,marked,actual_bell]
  exact and_congr_left' (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Counter
