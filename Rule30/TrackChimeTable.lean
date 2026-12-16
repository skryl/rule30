import Rule30.TrackChimeGap

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- First and last gaps. The gap just before the warning is not
unique. Both alternatives occur in the final zero-tail division. -/
def startGap (v : Nat) := v=22 ∨ v=27

private theorem entryTable (p : Fin 8) (a : Fin 7) :
    p.val≠5 →
    (value 0 p.val (a.val+7)=22 ∨ value 0 p.val (a.val+7)=27) →
    (p.val+(a.val+7))%8≠5 := by
  decide +revert +kernel

private theorem middleTable (p : Fin 8) (a : Fin 7) :
    p.val≠5 → value 0 p.val (a.val+7)=13 →
      (a.val+7=10 ∧ (p.val+(a.val+7))%8=4) ∨
      (p.val+(a.val+7))%8=3 ∨ (p.val+(a.val+7))%8=7 := by
  decide +revert +kernel

private theorem finalTable (p : Fin 8) (a : Fin 7) :
    p.val=4 ∨ p.val=3 ∨ p.val=7 → value 0 p.val (a.val+7)=22 →
      p.val=4 ∧ a.val+7=10 := by
  decide +revert +kernel

private theorem longTable (x : Fin 35) (a : Fin 7) :
    (value x.val 5 8=22 ∨ value x.val 5 8=27) →
    value x.val 5 (a.val+7)≠13 := by
  decide +revert +kernel

private theorem constant (x : Nat) (a : i<8) (b : i≠5) (d : Nat) :
    value x i d=value 0 i d := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem decode {x : Nat} (hx : x<35) (d1 : 7≤j-i ∧ j-i≤13)
    (d2 : 7≤k-j ∧ k-j≤13) (d3 : 7≤l-k ∧ l-k≤13)
    (first : startGap (value x (i%8) (j-i)))
    (second : value x (j%8) (k-j)=13)
    (third : value x (k%8) (l-k)=22) :
    k=j+10 ∧ l=j+20 := by
  obtain ⟨a,ea⟩ : ∃a : Fin 7,j-i=a.val+7 := ⟨⟨j-i-7,by omega⟩,by dsimp;omega⟩
  obtain ⟨b,eb⟩ : ∃b : Fin 7,k-j=b.val+7 := ⟨⟨k-j-7,by omega⟩,by dsimp;omega⟩
  obtain ⟨c,ec⟩ : ∃c : Fin 7,l-k=c.val+7 := ⟨⟨l-k-7,by omega⟩,by dsimp;omega⟩
  have y : j%8≠5 := by
    intro h
    by_cases u : i%8=5
    · rw [u,show j-i=8 by omega] at first
      rw [h,eb] at second
      exact longTable ⟨x,hx⟩ b first second
    rw [constant _ (by omega) u,ea] at first
    have v := entryTable ⟨i%8,by omega⟩ a u first
    dsimp at v
    omega
  rw [constant _ (by omega) y,eb] at second
  have z := middleTable ⟨j%8,by omega⟩ b y second
  dsimp only at z
  have r : k%8=4 ∨ k%8=3 ∨ k%8=7 := by omega
  rw [constant _ (by omega) (by omega),ec] at third
  have t := finalTable ⟨k%8,by omega⟩ c r third
  dsimp only at t
  omega

end Rule30.TrackChime
