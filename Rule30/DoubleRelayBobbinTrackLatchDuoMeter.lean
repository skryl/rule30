import Rule30.DoubleRelayBobbinTrackLatchDuoMeterRun
import Rule30.DoubleRelayBobbinTrackLatchDuoTwin

/-! The stream with one raw read per tick detects the Twin circuit
even if it begins arbitrarily late after the second contact.
It also works after inhibiting the first generated NAND. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
open Rotor.Front.Pair.Compass.Queue.Flare
open Rule30.ForwardLoom.Echo (reading)
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word)
open Center.Reverse renaming word → wrd

variable {x : Row} {A : Int} {a b c d : Bool} {t : Nat}

theorem rearmed (f : Twin.Aligned t A) (g : Twin.Loaded x A a b c d) :
    Armed (Twin.trial x A true) (site ((8*(t+2))%11)) := by
  let m := (8*(t+2))%11
  have k : site m+3<A-2 := by unfold site m;unfold Twin.Aligned at f;omega
  have v (j : Int) (l : j<A-2) : Twin.trial x A true j=bit (47+(j-site m)) := by
    rw [(g.level true).1 j l]
    exact same (by unfold site m;unfold Twin.Aligned at f;omega)
  change Armed _ (site m)
  refine ⟨fun j l=>v j (by omega),?_⟩
  rw [wrd,wrd,wrd,wrd,wrd,v _ (by omega),v _ (by omega),v _ (by omega),v _ (by omega),
    show site m-site m=0 by omega,show site m+1-site m=1 by omega,
    show site m+1+1-site m=2 by omega,show site m+1+1+1-site m=3 by omega]
  decide

def later (x : Row) (start cut : Nat) := ∃i,cut≤i ∧ mismatch x start i

theorem plain (f : Twin.Aligned t A) (g : Twin.Loaded (run x t) A a b c d)
    (start cut : Nat) : later x start cut ↔ ((a && b) || (c && d))=true :=
  (recurring (f.armed g) start cut).trans
    ((Column.equivalence (f.armed g)).symm.trans (Twin.verdict f g).1)

theorem blocked (f : Twin.Aligned t A) (g : Twin.Loaded x A a b c d)
    (start cut : Nat) : later (Twin.trial x A true) start cut ↔ (c && d)=true :=
  (recurring (rearmed f g) start cut).trans
    ((Column.equivalence (rearmed f g)).symm.trans (Twin.inhibited f g).1)

variable {P v : Word} {H : Prop} (h : Emitter P v H) (s : ¬H → Edge.Last P v)

def experiment (P v : Word) (i j : Nat) (inhibit : Bool) :=
  let x := Twin.board P v i j
  if inhibit then Twin.trial (run x (Twin.time P v j)) (Twin.approach P v j) true else x

include h

theorem selected (i j : Nat) (inhibit : Bool) (start cut : Nat) :
    later (experiment P v i j inhibit) start cut ↔
      ((!inhibit && Twin.pair P v i) || Twin.pair P v j)=true := by
  cases inhibit
  · simp only [experiment,Bool.false_eq_true,if_false,Bool.not_false,Bool.true_and,Twin.pair]
    have f := plain (Twin.aligned P v j) (Twin.contact i j h) start cut
    exact f
  simp only [experiment,if_true,Bool.not_true,Bool.false_and,Bool.false_or,Twin.pair]
  have f := blocked (Twin.aligned P v j) (Twin.contact i j h) start cut
  exact f

include s

theorem quiet (no : ¬H) (i j : Nat) (inhibit : Bool) (start cut : Nat) :
    ¬later (experiment P v i j inhibit) start cut := by
  rw [selected h,Bool.or_eq_true,Bool.and_eq_true]
  exact fun e => no (e.elim (fun f=>Twin.hit h s f.2) (Twin.hit h s))

theorem late (floor : Nat) :
    (∃k,floor≤k ∧ ∀n m inhibit start cut,
      later (experiment P v (k+88*n) (k+88*n+88*(m+1)) inhibit) start cut) ↔ H := by
  constructor
  · rintro ⟨k,_,g⟩
    exact Classical.byContradiction (fun no => quiet h s no _ _ _ _ _ (g 0 0 false 0 0))
  intro u
  obtain ⟨k,l,g⟩ := (Twin.train h s floor).mpr u
  refine ⟨k,l,fun n m i t r => ?_⟩
  rw [selected h,show k+88*n+88*(m+1)=k+88*(n+m+1) by omega,g,g,Bool.or_true]

omit h s
namespace Script
open Edge.Script (word correct last)
variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem inspect (floor : Nat) :
    (∃k,floor≤k ∧ ∀n m inhibit start cut,
      later (experiment Edge.Script.P (word q z) (k+88*n) (k+88*n+88*(m+1)) inhibit) start cut) ↔
      Halts (Two.step q) (Two.stopped q) z := late (correct q z) (last q z) floor

end Script
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Meter
