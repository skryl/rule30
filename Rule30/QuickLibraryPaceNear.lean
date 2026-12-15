import Rule30.QuickLibraryPaceQuiet

/-!
As the pulse approaches the detector the quiet part may stop
covering the whole window. Check the last four possible alignments
against all continuations, including every intermediate tick.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet Plan.Packed

private def dry (r k w : Nat) (xs : List Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let fast := cueLoss.testBit k
    (decide (2≤w ∧ k≤r ∧ r-k+10≤w) &&
      xs.all (fun z => decide ((z >>> (r-k)) % 1024 ≠ pulse))) &&
    dry r (k+1) (Trace.width fast w) (Trace.next fast w xs) n

variable {x : Row} {j : Int} {r k w n : Nat} {xs : List Nat}

private theorem dry_sound (h : Trace.window x j w ∈ xs) (site : j+↑r=↑k)
    (ok : dry r k w xs n=true) (t : Nat) (lt : t<n) :
    ¬marker.fires (run x t) := by
  induction n generalizing x j k w xs t with
  | zero => omega
  | succ n ih =>
    rw [dry,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨width,le,fits⟩,test⟩,rest⟩
    cases t with
    | zero =>
      exact no_pulse (Trace.real x j w) (r-k) (by omega) fits
        (of_decide_eq_true (List.all_eq_true.mp test _ h))
    | succ t =>
      rw [show t+1=1+t by omega,run_add]
      exact ih (Trace.propagate h width _) (by omega) rest t (by omega)

private def pairWord :=
  let v := Tile.cue.view 11
  join 1 96 (join 1 48 v v) pulse

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem verified : ∀ i : Fin 4, dry (96-12*(i.val+1)) 0 106 [pairWord] 36=true := by
  decide +kernel

theorem near (bed : Bed x j 11 (track (n+2))) (ready : Has x j 10 pulse)
    (a : j=12*↑r) (b : 1≤r) (c : r≤4) (t : Nat) (ht : t<36) :
    ¬marker.fires (run x t) := by
  rw [track_cons] at bed
  have h : Has x (j-48) 48 (Tile.cue.view 11) := bed.head
  have tail : Bed x (j-48) 11 (track (n+1)) := bed.tail
  rw [track_cons] at tail
  have g : Has x (j-48-48) 48 (Tile.cue.view 11) := tail.head
  have pair := g.append (m:=48) (b:=Tile.cue.view 11)
    (by rw [show j-48-48+↑(48:Nat)=j-48 by omega];exact h)
  have word : Has x (j-48-48) 106 pairWord := pair.append
    (by rw [show j-48-48+↑(48+48:Nat)=j by omega];exact ready)
  have present : Trace.window x (j-48-48) 106 ∈ [pairWord] := by
    rw [Trace.crop word (Nat.le_refl _),List.mem_singleton]
    decide +kernel
  have check := verified ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel b] at check
  exact dry_sound present (by omega) check t ht

end Rule30.Quick.Seven.Library.Braid.Pace
