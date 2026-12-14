import Rule30.WatchHeadEmitterRelease

/-!
The two selected signals are both raw bits and literal hold
decisions. At the same moment a near copy and a far copy of the
bank selector are written on one tick, with the far copy on the
fourth ray past the left edge.
-/
namespace Rule30.HeadEmitter
open Ruler (frame add)
open HeadRom (Deck)
open Packet (evolve)

def holds (x : Row) (j : Int) := frame x 1 j==frame x 2 j

theorem choice (c : Bool) (d : Deck) (s : Nat) (b : Bool) :
    select (frame (live c d s) (wait b))=(c ^^ b) := by
  rw [select,live,←add,←add,conductor]
  cases b <;> simp [wait,show (32*s+1+15+1)%2=1 by omega,
    show (32*s+1+1)%2≠1 by omega]

theorem rails (c : Bool) (d : Deck) (s : Nat) (b : Bool) :
    let x := frame (live c d s) (wait b)
    x (-10)=(!c && b) ∧ x (-6)=(c && b) ∧
      holds x (-8)=x (-10) ∧ holds x (-3)=x (-6) := by
  dsimp only [holds]
  have a : wait b≤15 := by cases b <;> decide
  rw [←add,←add]
  have f (n : Nat) (l : n≤2) (j : Int) (lo : -10≤j) (hi : j≤0) :=
    fixed c d s (wait b+n) (by omega) j lo hi
  rw [fixed c d s (wait b) (by omega) (-10) (by decide) (by decide),fixed c d s (wait b) (by omega) (-6) (by decide) (by decide),
    f 1 (by decide) (-8) (by decide) (by decide),f 2 (by decide) (-8) (by decide) (by decide),
    f 1 (by decide) (-3) (by decide) (by decide),f 2 (by decide) (-3) (by decide) (by decide)]
  cases c <;> cases b <;> decide +kernel

def target (s : Nat) (b : Bool) := edge (32*s+1+wait b)+4

theorem writes (c : Bool) (d : Deck) (s : Nat) (pos : 0<s) (b : Bool) :
    let x := frame (live c d s) (wait b)
    x (target s b)=true ∧
      frame x 1 (target s b)=select x ∧ select x=(c ^^ b) := by
  have h := choice c d s b
  refine ⟨?_,?_,h⟩
  · dsimp only
    rw [live,←add,target]
    generalize e : 32*s+1+wait b=t
    obtain ⟨n,z⟩ : ∃ n,t=n+3 := ⟨t-3,by omega⟩
    rw [z];exact fourth c d n
  dsimp only
  rw [select,live,←add,←add,target,←Nat.add_assoc (32*s+1) (wait b) 1]
  generalize e : 32*s+1+wait b=t
  obtain ⟨n,z⟩ : ∃ n,t=n+5 := ⟨t-5,by omega⟩
  rw [z,show edge (n+5)+4=edge (n+6)+6 by unfold edge;omega]
  exact (sixth c d n).trans (echo c d (n+5))

theorem distance (s : Nat) (b : Bool) : target s b≤ -64*↑s := by
  unfold target edge
  omega

theorem mode (c : Bool) (d : Deck) (s : Nat) : (!live c d s (-1))=c := by
  rw [live,conductor,decide_eq_true (by omega)];simp

end Rule30.HeadEmitter
