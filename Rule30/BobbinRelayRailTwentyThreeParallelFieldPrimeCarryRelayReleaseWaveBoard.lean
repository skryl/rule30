import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseInitial
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveStep

/-!
Attach the periodic band after the strobe. One initial patch
depends on the formula structure and assignment. Its two exteriors
are fixed for all input lengths and both formula results.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave


open Rule30.Pulse.Five (Formula)
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def feeder := Rec.concat panel.testBit 559 supply
def seed (a : α → Bool) (v : Tally.Program α) :=
  Setup.seed a v (Initial.pad v) feeder
def initial (a : α → Bool) (u : Tally.Program α) (r : Formula α) :=
  steps (seed a (Initial.program u r)) 2
def board (a : α → Bool) (u : Tally.Program α) (r : Formula α) :=
  RingScan.row (initial a u r)

theorem launch (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let v := Initial.program u r
    let x := seed a v
    let i := Initial.index a u r
    watch x (Initial.wall v+559) i (r.eval a) ∧ drop x (Initial.wall v+559)=supply := by
  obtain ⟨h,p,l⟩ := Setup.launch a (Initial.program u r) (Initial.pad (Initial.program u r)) feeder
  have e : Setup.base (Initial.program u r) (Initial.pad (Initial.program u r))+Tally.total a (Initial.program u r)=
      4*Initial.index a u r+(r.eval a).toNat := (Initial.align a u r).1
  rw [e] at h p
  have w := Stage.unpack l
  have ok : Works (r.eval a) := by cases r.eval a;exact low;exact high
  exact ⟨transmit (by unfold Initial.wall Setup.wall;omega) h p w.1 ok,w.2⟩

theorem enter (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    let t := Initial.start a u r
    let x := initial a u r
    Future (steps x t) (Initial.ray u r+2) (gap (r.eval a)) ∧ drop (steps x t) (Initial.ray u r+2)=band := by
  obtain ⟨h,p⟩ := launch a u r
  have g := arrive h p
  rw [show date (Initial.index a u r)=2+Initial.start a u r by unfold date Initial.start;omega,steps_add] at g
  exact g

theorem active (a : α → Bool) (u : Tally.Program α) (r : Formula α) :
    Active (steps (initial a u r) (Initial.start a u r+1)) (Initial.ray u r+2) (r.eval a) (r.eval a) :=
  hand (enter a u r).1 (enter a u r).2

theorem east (a : α → Bool) (u : Tally.Program α) (r : Formula α)
    (z : Int) (h : 0<z) : board a u r z=false := RingScan.blank _ _ h

theorem west (a : α → Bool) (u : Tally.Program α) (r : Formula α) (j : Nat) :
    board a u r (-↑(Initial.ray u r+2+j:Nat))=tiles rowWord j := by
  have e := (launch a u r).2
  have h : Future (seed a (Initial.program u r)) (Initial.ray u r+2) Switch.two.reverse := by
    have v := (launch a u r).1
    rw [watch,prefixAt,Crystal.film,show Initial.index a u r+8=
      (Initial.index a u r+7)+1 by omega,append_train,List.reverse_append,
      show (Twin.train cycle48.reverse [] 1).reverse=Switch.two.reverse++cycle48.drop 2 by rfl,
      List.append_assoc,List.append_assoc,List.append_assoc] at v
    obtain ⟨p,_⟩ := Live.split v
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact p
  have q : trace (steps (seed a (Initial.program u r)) 2) (Initial.ray u r+2) 2=Switch.two := by
    rw [Future,List.length_reverse,List.reverse_reverse] at h
    exact h
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(Initial.ray u r+2+j:Nat):Int).toNat=Initial.ray u r+2+j by omega]
  change drop (initial a u r) (Initial.ray u r+2) j=_
  have g : drop (seed a (Initial.program u r)) (Initial.ray u r+2)=supply := e
  rw [initial,Repeat.before,q,g,shifted]

theorem projection (u : Tally.Program α) (r : Formula α) :
    ∃q : Int → Pin α,∀a z,board a u r z=Positive.load a (q z) := by
  have w (z : Int) : ∃p : Pin α,∀a,board a u r z=Positive.load a p := by
    by_cases e : 0<z
    · exact ⟨.z,fun a => east a u r z e⟩
    obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
    have g (a : α → Bool) : board a u r (-↑i)=initial a u r i := by
      rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]
    by_cases l : i<Initial.wall (Initial.program u r)
    · obtain ⟨q,v⟩ := Setup.wire (Initial.program u r) (Initial.pad (Initial.program u r)) i l
      exact ⟨q,fun a => (g a).trans (v a feeder)⟩
    obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    have h (a : α → Bool) : initial a u r i=fillTrace Switch.two feeder j := by
      rw [q]
      exact congrFun (Setup.tail a (Initial.program u r) (Initial.pad (Initial.program u r)) feeder) j
    cases y : fillTrace Switch.two feeder j
    · exact ⟨.z,fun a => ((g a).trans (h a)).trans y⟩
    exact ⟨.o,fun a => ((g a).trans (h a)).trans y⟩
  exact ⟨fun z => Classical.choose (w z),fun a z => Classical.choose_spec (w z) a⟩

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
