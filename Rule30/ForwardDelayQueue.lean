import Rule30.ForwardDelayRead
import Rule30.CompassSpanBinary

/-!
Every installed Queue has two guaranteed contacts at the required
relative delays. The bit pair obtained by the local walks is the
physical launch pair, including when the current tape was generated.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel install launch skip)
open Pulse (Word)
open CTS (Program)

def beat (p : Program) (j : Nat) := (panel p).P*2^j

theorem positive (p : Program) (j : Nat) : 0<beat p j :=
  Nat.mul_pos ((panel p).e.positive (panel p).i) (Nat.two_pow_pos j)

theorem multiple (p : Program) (j : Nat) : 4∣beat p j := by
  have k : (panel p).P=Tally.period (Queue.data p).length*16 := rfl
  rw [beat,k]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (by decide : 4∣16) _) _

theorem twiceBeat (p : Program) (j : Nat) : beat p (j+1)=2*beat p j := by
  rw [beat,beat,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]

theorem fourBeat (p : Program) (j : Nat) : beat p (j+2)=4*beat p j := by
  rw [twiceBeat,twiceBeat];omega

theorem nextBeat (p : Program) (j : Nat) : beat p (j+3)=8*beat p j := by
  rw [twiceBeat,fourBeat];omega

theorem difference (p : Program) (j k : Nat) (w : Word) :
    Rightmost (frame (install p j w) (beat p k)) (install p j w) ((panel p).tap k) := by
  let q := panel p
  change Rightmost (q.after (q.stream (launch j w)) (2^k)) (q.stream _) _
  have r := q.stride (launch j w) k 1
  have u := q.periodic (launch j w) k 1
  rw [Nat.mul_one] at r u
  rw [q.clock]
  exact ⟨by rw [r];simp [q],u⟩

theorem narrow (p : Program) (j : Nat) :
    -(panel p).tap j<↑(2*beat p j:Nat) := by
  have e : (0-(panel p).tap j).toNat<2*beat p j := ForwardQueue.timing p j
  omega

theorem symbol (p : Program) (j : Nat) (w : Word) :
    let q := panel p
    let x := install p j w
    let U := beat p j
    ForwardSlice.combine (frame x U (q.tap (j+1))) (frame x (3*U) (q.tap (j+2)))=w.head? := by
  have z : (panel p).P*skip j false=3*beat p j := by
    rw [skip,if_neg (by decide),Nat.mul_add,←beat,←beat,twiceBeat]
    omega
  have h := Span.Binary.head (panel p) j w
  rw [Span.Binary.letter,Queue.Panel.after,Queue.Panel.after,z] at h
  exact h

theorem encounter (p : Program) (j : Nat) (w : Word) {i : Int}
    (a : (panel p).tap (j+1)≤i) (b : i≤0) :
    let x := install p j w
    let U := beat p j
    read U (view x (opening U) i)=
      ⟨view x (finish U) ((panel p).tap (j+2)-1),w.head?⟩ := by
  have g := difference p j (j+1) w
  have h := difference p j (j+2) w
  have r := narrow p (j+1)
  have s := narrow p (j+2)
  have v := ForwardQueue.clearance p (j+1)
  rw [twiceBeat] at g r
  rw [fourBeat] at h s
  have e := both g h (multiple p j) a (by omega) ((panel p).decreasing (by omega :
    j+1<j+2)) (by omega)
  have z := symbol p j w
  dsimp only at z
  rw [z] at e
  exact e

end Rule30.ForwardDelay
