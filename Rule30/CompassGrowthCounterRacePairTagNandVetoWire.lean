import Rule30.CompassGrowthCounterRacePairTagNandResult

/-!
Track eight sites of the incoming eastern wire in the original
26 phases. Every mask contains at most six prefix words. Each
transition checks both possible new high cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
namespace Veto
open Queue.Flare (Band Valid bit)
open Cancel (meet)
open Center.Reverse (word)

def mask : Nat → Nat
  | 0 => 2^79+2^103+2^239
  | 1 => 2^33+2^57+2^113+2^185+2^241
  | 2 => 2^28+2^52+2^156+2^228
  | 3 => 2^38+2^62+2^86+2^166+2^214+2^230
  | 4 => 2^119+2^135+2^167+2^247
  | 5 => 2^16+2^144+2^184+2^200
  | 6 => 2^25+2^113+2^241+2^249
  | 7 => 2^15+2^27+2^47+2^155+2^175
  | 8 => 2^32+2^64+2^80+2^192+2^208
  | 9 => 2^88+2^96+2^112+2^216+2^224+2^240
  | 10 => 2^49+2^97+2^153
  | 11 => 2^50+2^90+2^178+2^218+2^238
  | 12 => 2^62+2^70+2^150+2^190
  | 13 => 2^66+2^106+2^130+2^194+2^234+2^242
  | 14 => 2^60+2^84+2^140+2^204
  | 15 => 2^71+2^87+2^119+2^199+2^215
  | 16 => 2^33+2^161+2^209
  | 17 => 2^90+2^114+2^178+2^242
  | 18 => 2^62+2^150
  | 19 => 2^66+2^194+2^242
  | 20 => 2^62+2^206
  | 21 => 2^66+2^114+2^194
  | 22 => 2^61+2^205
  | 23 => 2^69+2^117+2^197
  | 24 => 2^40+2^216
  | _ => 2^76+2^108+2^236

private theorem valid (s : Nat) (l : s<26) :
    Valid (Queue.Flare.phase (18+s)) (decide (s%2=1)) 8 (mask s) (mask ((s+1)%26)) := by
  rcases show s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨
    s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 ∨
    s=19 ∨ s=20 ∨ s=21 ∨ s=22 ∨ s=23 ∨ s=24 ∨ s=25 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def wireOrigin (n : Nat) := Queue.Flare.site (11*(n+1)+1)

theorem moving (n t : Nat) :
    Band (run (upperWire n) t) (Queue.Flare.center (wireOrigin n) (18+t)) (Queue.Flare.phase (18+t)) 8 (mask (t%26)) := by
  induction t with
  | zero =>
    refine ⟨(launched n).1,?_⟩
    have f (i : Nat) (h : i<8) : upperWire n (head (n+1)+↑i)=
        (if i=1 then true else bit (25+↑i)) := by
      rw [upperWire,Growth.replace,wire,upper,
        if_pos (show head (n+1)+↑i<head (n+2) by unfold head;omega),ether,Queue.Flare.same (j:=25+↑i) (by unfold head;omega)]
      simp [show ((↑i:Int)=1) ↔ i=1 by omega]
    rw [show Queue.Flare.center (wireOrigin n) (18+0)=head (n+1) by unfold Queue.Flare.center wireOrigin Queue.Flare.site head;omega,run]
    have a : word (upperWire n) (head (n+1)) 8=103 := by
      have g : word (upperWire n) (head (n+1)) 8=
          word (fun j => if j=1 then true else bit (25+j)) 0 8 :=
        Center.words_equal (fun i h => by rw [Int.zero_add,f i h];simp [show ((↑i:Int)=1) ↔ i=1 by omega])
      rw [g];decide +kernel
    rw [a];decide +kernel
  | succ t ih =>
    have h : Band (run (upperWire n) t) (Queue.Flare.center (wireOrigin n) (18+t)) (Queue.Flare.phase (18+t%26))
        8 (mask (t%26)) := ih.phase (by
          rw [Queue.Flare.modulo (18+t),Queue.Flare.modulo (18+t%26),
            show (18+t)%26=(18+t%26)%26 by omega])
    have e := h.next (valid (t%26) (by omega))
    rw [show Queue.Flare.center (wireOrigin n) (18+t)-Queue.Flare.back (decide (t%26%2=1))=Queue.Flare.center (wireOrigin n) (18+(t+1))
        by unfold Queue.Flare.center Queue.Flare.back;split <;> simp_all only [decide_eq_true_eq] <;> omega,
      show (t%26+1)%26=(t+1)%26 by omega] at e
    apply e.phase
    rw [Queue.Flare.modulo (18+(t+1)),show (18+(t+1))%26=(18+t%26+1)%26 by omega,
      ←Queue.Flare.modulo]
    unfold Queue.Flare.phase Queue.Flare.back
    split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem entrance (n : Nat) :
    (mask 3).testBit (word (run (switched n) (meet n)) 12 8)=true := by
  have h := (moving n (meet n)).2
  rw [show meet n%26=3 by unfold meet Cancel.base;omega,
    show Queue.Flare.center (wireOrigin n) (18+meet n)=12 by unfold Queue.Flare.center wireOrigin Queue.Flare.site meet Cancel.base;omega] at h
  rw [Center.words_equal (y:=run (upperWire n) (meet n))
    (fun _ l => free (by unfold Cancel.right;omega))]
  exact h

end Veto

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
