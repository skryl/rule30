import Rule30.CompassRingCoverRead
import Rule30.StripBits

/-!
Extend coverage to every integer position. On the west the relevant
part of the empty input already travels left with period eight. On
the east the original spatial period is enough throughout the search.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Cover
open Packet (evolve)
open Ruler (frame)

theorem edge : Center.Edge emptyRow (-834) := by
  have a := HeadPilot.leftmost.after 417
  rw [board]
  exact ⟨a.1,fun i h => a.2 _ (by omega)⟩

set_option maxRecDepth 15000 in
private theorem aligned :
    (evolve start 8 >>> 950)%2^285=(start >>> 966)%2^285 := by decide +kernel

set_option exponentiation.threshold 320 in
theorem moved (j : Int) (h : j≤-550) : run emptyRow 8 (j-8)=emptyRow j := by
  by_cases b : j< -834
  · rw [(edge.after 8).2 _ (by omega),edge.2 _ b]
  let i := (j+834).toNat
  have l : i<285 := by unfold i; omega
  have e := congrArg (fun u : Nat => u.testBit i) aligned
  dsimp only at e
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true l,
    Bool.true_and,Bool.true_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    startBits.after (m:=1300) 8 (by decide) _ (by omega),
    startBits _ (by omega),show (-1800:Int)+↑(8:Nat)+↑(950+i:Nat)=j-8 by unfold i;omega,
    show (-1800:Int)+↑(966+i:Nat)=j by unfold i;omega] at e
  exact e

theorem shift (j : Int) (t : Nat) (h : j+↑t≤-550) :
    run emptyRow (8+t) (j-8)=run emptyRow t j := by
  induction t generalizing j with
  | zero => exact moved _ (by omega)
  | succ t ih =>
    rw [←Nat.add_assoc,run,run,Rule30.step,Rule30.step,
      show j-8-1=j-1-8 by omega,show j-8+1=j+1-8 by omega,
      ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]

theorem west (j : Int) (t n : Nat) (h : j+↑t≤-550) :
    run emptyRow (8*n+t) (j-8*↑n)=run emptyRow t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 8*(n+1)+t=8+(8*n+t) by omega,show j-8*↑(n+1:Nat)=j-8*↑n-8 by omega,
      shift _ _ (by omega),ih]

theorem east (j : Int) (t n : Nat) (h : 7≤j-↑t) :
    run emptyRow t (j+143*↑n)=run emptyRow t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := HeadPilot.ends (417+t) (j+143*↑n-↑t) (by omega)
    rw [Ruler.add,←board,frame,frame,show j+143*↑n-↑t+143+↑t=j+143*↑(n+1:Nat) by omega,
      Int.sub_add_cancel] at g
    exact g.trans ih

private theorem offsets (a : Bool) (k : Nat) : dt a k+dx a k=k := by
  cases a <;> simp [dt,dx]

theorem everywhere (a : Bool) (i : Int) (p : Nat) (hp : p<32) :
    ∃ t, Occurs a i p.testBit t := by
  by_cases l : i< -1097
  · let n := (-1090-i).toNat/8
    let j := i+8*↑n
    have u : -1097≤j := by unfold j n;omega
    have v : j≤-1090 := by unfold j n;omega
    obtain ⟨t,ht,g⟩ := middle a j u (by omega) p hp
    refine ⟨8*n+t,?_⟩
    intro k hk
    have := offsets a k
    rw [Nat.add_assoc,show i+↑(dx a k)=j+↑(dx a k)-8*↑n by unfold j;omega,
      west _ _ _ (by omega),g k hk]
  by_cases r : 950<i
  · let n := (i-523).toNat/143
    let j := i-143*↑n
    have u : 523≤j := by unfold j n;omega
    have v : j≤665 := by unfold j n;omega
    obtain ⟨t,ht,g⟩ := middle a j (by omega) (by omega) p hp
    refine ⟨t,?_⟩
    intro k hk
    have := offsets a k
    rw [show i+↑(dx a k)=j+↑(dx a k)+143*↑n by unfold j;omega,
      east _ _ _ (by omega),g k hk]
  obtain ⟨t,_,g⟩ := middle a i (by omega) (by omega) p hp
  exact ⟨t,g⟩

theorem allFive (a : Bool) (i : Int) (f : Nat → Bool) : ∃ t, Occurs a i f t := by
  obtain ⟨t,h⟩ := everywhere a i _ (StripBits.small f 5)
  exact ⟨t,fun k l => (h k l).trans (StripBits.label _ _ _ l)⟩

end Rule30.Rotor.Front.Pair.Compass.Ring.Cover
