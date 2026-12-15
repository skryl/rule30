import Rule30.WatchHeadCanalDuplexRhythm

/-! A fixed-width encoding on a common periodic western tail.
The automatic variant selects width solely by tape length. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Beat (encode)
set_option maxRecDepth 4500

def input (B : Nat) (w : Bits) := (device B (flags w) (depth w) w).physical
def code (B : Nat) := encode (width B) (input B)
def automatic := Beat.stack width input

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Beat.stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

theorem installed (w : Bits) : automatic.row w=(code w.length).row w := embedded width input w

private theorem extent (L : Nat) (f : Bits → Row) (w : Bits) :
    (encode L f).start w=9 ∧ ((encode L f).data w).length=L := ⟨rfl,List.length_ofFn⟩

theorem footprint (B : Nat) (w : Bits) :
    (code B).start w=9 ∧ ((code B).data w).length=width B := extent _ _ w

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

theorem incoming : input B (raw xs n b)=physical B xs n b := by
  rw [input,scale,recover];rfl

private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]


variable (a : size xs.length n≤B)
include a

theorem blank (i : Int) (h : boundary B≤i) : physical B xs n b i=false := by
  let q := inlet B xs n b
  have g : Focus.origin (reference xs n) radius := by
    have z : Focus.origin (seed program) radius := Focus.room _
    exact ⟨z.1,fun i h => Focus.blank _ _ z ((seed program).P*offset xs.length n (mode xs)) i h⟩
  have c : q.ref.tap (q.address+1)≤q.ref.d := by
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have e : radius-q.shift≤i := by
    change radius-((reference xs n).tap (address xs.length n+1)-ray B)≤i
    have r : address xs.length n+1<3*deadline B+2 := by
      have := bySize xs n
      have := Beat.allowance a
      unfold address;omega
    have l := (seed program).decreasing r
    rw [reference,Focus.location]
    unfold boundary Fixed.rightEdge at h
    omega
  have f : Focus.origin q.ref radius := g
  have p := f.1
  change q.physical i=false
  rw [q.upper i (by unfold Cable.Duplex.Inlet.shift at e;omega)]
  exact Focus.blank _ radius f _ _ (by omega)

theorem encoded : (code B).row (raw xs n b)=physical B xs n b :=
  assemble (boundary B) (input B) _ _ (incoming B xs n b) (synced B xs n b).armed.1 (blank B xs n b a)

theorem trace : Beat.Trace Prefix.alarm (raw xs n b) (clock B xs n b) := by
  refine ⟨loaded ..,rfl,rfl,steady xs n b,?_,actualAlarm B xs n b a⟩
  intro t h
  rw [actual]
  rw [length] at h
  apply quiet B xs n b a
  have := Beat.monotone a
  have := room B
  unfold missTime Cable.Oscillator.delay
  omega

theorem initialized :
    (Beat.simulation Prefix.alarm).Rel (CTS.initial program (raw xs n b)) ((code B).row (raw xs n b)) := by
  rw [encoded B xs n b a,←actual B xs n b]
  exact (trace B xs n b a).initial

end Rule30.SparseTag.Tide.Duplex.Challenge
