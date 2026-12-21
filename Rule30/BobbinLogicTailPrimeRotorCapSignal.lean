import Rule30.BobbinLogicTailPrimeRotorCapClock
import Rule30.HiddenTileRestartInverse

/-!
Position the first cell of the bell at site zero. An early report
precedes the cutoff by 48 ticks. A late report would trail it by 120.
In the latter case the entire boundary needed to prepare the cutoff
has a fixed twelve-tick history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Cap
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Program (epochs wall cap seed board clock)
open Rule30.Selector.Weighted.Receiver.Live (bell)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def stop (l : Nat) := 65470+672*epochs l
def jumps (l : Nat) := 331+3*epochs l
def cut (l : Nat) := wall l+27524+224*jumps l
def station (v : List Bool) := HiddenTile.Fir.view (Program.board v) (-10984)
def detector : Detector := ⟨0,bell.pattern,bell.nonempty⟩

variable {v : List Bool} {t : Nat}

theorem reports (v : List Bool) :
    Program.clock v=65422+672*epochs v.length+168*(Program.bit v).toNat := by
  unfold Program.clock Terminal.date Program.rank
  omega

theorem pair (v : List Bool) (t : Nat) :
    Rule30.run (station v) t (↑t-↑(stop v.length))=
      steps (Program.seed v) (2+t) (cut v.length+68) ∧
    Rule30.run (station v) t (↑t-↑(stop v.length)+1)=
      steps (Program.seed v) (2+t) (cut v.length+67) := by
  rw [station,HiddenTile.Fir.view_run,HiddenTile.Fir.view,HiddenTile.Fir.view,Program.board]
  constructor
  · exact Terminal.tap _ _ _ _ _ _ (by unfold cut Terminal.extent jumps cap;omega)
      (by unfold stop Terminal.origin cut jumps;omega)
  · exact Terminal.tap _ _ _ _ _ _ (by unfold cut Terminal.extent jumps cap;omega)
      (by unfold stop Terminal.origin cut jumps;omega)

private theorem boot (v : List Bool) (l : t≤17268) (j : Nat) :
    steps (Program.seed v) t (cut v.length+j)=level t j := by
  have e := (Program.ready v).2
  have p : drop (Program.seed v) (wall v.length+18844)=stock := by
    rw [Rec.split,e,Rule30.Selector.Weighted.Receiver.tail]
  rw [show cut v.length+j=(wall v.length+18844)+(14*(620+16*jumps v.length)+j)
      by unfold cut;omega,early p (by unfold jumps;omega)]
  unfold level
  rw [show (14*(620+16*jumps v.length)+j)%14=j%14 by omega]

theorem follows (h : Program.bit v=true) (l : t≤stop v.length) :
    Rule30.run (station v) t (↑t-↑(stop v.length))=(drive t).testBit 0 ∧
    Rule30.run (station v) t (↑t-↑(stop v.length)+1)=(drive t).testBit 1 := by
  rw [(pair v t).1,(pair v t).2,(code t).1,(code t).2]
  by_cases a : 2+t≤17268
  · exact ⟨boot _ a _,boot _ a _⟩
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 17268≤2+t by omega)
  obtain ⟨g,d⟩ := Program.ready v
  have p := (feed (by unfold wall;omega) g d).laps (jumps v.length)
  have z := after (t:=j) p.pulses p.field (by
    unfold Program.rank jumps; rw [h];unfold stop at l;simp only [Bool.toNat_true];omega)
  rw [←steps_add,←e,←cut] at z
  unfold level at z ⊢
  rw [show (2+t)%12=j%12 by omega]
  exact z

theorem high (h : Program.bit v=true) :
    Rule30.run (station v) (stop v.length) 0=true := by
  have p := (follows h (Nat.le_refl _)).1
  rw [Int.sub_self,(code _).1,level,show (2+stop v.length)%12=0 by unfold stop;omega] at p
  exact p

theorem word (v : List Bool) (t : Nat) :
    detector.fires (Rule30.run (station v) t) ↔ bell.fires (Rule30.run (Program.board v) t) := by
  rw [station,HiddenTile.Fir.view_run]
  constructor
  · intro h j
    have u : HiddenTile.Fir.view (Rule30.run (Program.board v) t) (-10984)
        (0+↑j.val)=bell.pattern.get j := h j
    rw [Int.zero_add,HiddenTile.Fir.view] at u
    exact u
  intro h j
  change HiddenTile.Fir.view (Rule30.run (Program.board v) t) (-10984)
    (0+↑j.val)=bell.pattern.get j
  rw [Int.zero_add,HiddenTile.Fir.view]
  exact h j

end Field.Pair.Prime.Rotor.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
