import Rule30.QuickLibraryLookupQuiet

/-!
As the pulse approaches the detector the quiet part may stop
covering the whole window. Check the last four possible alignments
against all continuations, including every intermediate tick.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Plan.Packed Pace

private def dry (r k w : Nat) (xs : List Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let fast := loss.testBit k
    (decide (2≤w ∧ k≤r ∧ r-k+10≤w) &&
      xs.all (fun z => decide ((z >>> (r-k)) % 1024 ≠ Pace.pulse))) &&
    dry r (k+1) (Trace.width fast w) (Trace.next fast w xs) n

variable {x : Row} {j : Int} {r k w n : Nat} {xs : List Nat}

private theorem dry_sound (h : Trace.window x j w ∈ xs) (site : j+↑r=↑k)
    (ok : dry r k w xs n=true) (t : Nat) (lt : t<n) :
    ¬Pace.marker.fires (run x t) := by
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


private def pairWord (b c : Bool) :=
  let low := (Tile.cell b).view 11
  let high := (Tile.cell c).view 11
  join 1 192 (join 1 96 low high) Pace.pulse

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
private theorem verified (b c : Bool) : ∀ i : Fin 4,
    dry (192-24*(i.val+1)) 0 202 [pairWord b c] 72=true := by
  cases b <;> cases c <;> decide +kernel

theorem near {p : Table} (bed : Bed x j 11 (cells p (n+2))) (ready : Has x j 10 Pace.pulse)
    (a : j=24*↑r) (b : 1≤r) (c : r≤4) (t : Nat) (ht : t<72) :
    ¬Pace.marker.fires (run x t) := by
  rw [cells] at bed
  have h : Has x (j-96) 96 ((Tile.cell (p (n+1))).view 11) := bed.head
  have tail : Bed x (j-96) 11 (cells p (n+1)) := bed.tail
  rw [cells] at tail
  have g : Has x (j-96-96) 96 ((Tile.cell (p n)).view 11) := tail.head
  have pair := g.append (m:=96) (b:=(Tile.cell (p (n+1))).view 11)
    (by rw [show j-96-96+↑(96:Nat)=j-96 by omega];exact h)
  have word : Has x (j-96-96) 202 (pairWord (p n) (p (n+1))) := pair.append
    (by rw [show j-96-96+↑(96+96:Nat)=j by omega];exact ready)
  have present : Trace.window x (j-96-96) 202 ∈ [pairWord (p n) (p (n+1))] := by
    rw [Trace.crop word (Nat.le_refl _),List.mem_singleton]
    cases p n <;> cases p (n+1) <;> decide +kernel
  have check := verified (p n) (p (n+1)) ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel b] at check
  exact dry_sound present (by omega) check t ht

end Rule30.Quick.Seven.Library.Braid.Lookup
