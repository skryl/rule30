import Rule30.WatchHeadCanalDockTap

/-! A period-two raw table. The prepared frame is finite between
a common period-533 wall and the right zero tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
open Age.Writes (prog goal)

variable {s : Deck} {u : Nat}

namespace Frame
variable (f : Frame s u)

def sender (w : Word) : Clock where
  x := f.row
  d := 7-↑u
  P := 2
  E := launch 0 w
  B := fun j => witness (bottom s u) (7-↑u) (2^(1+j))
  H := by simpa using Top.returns (k:=0) (P:=2) f.top (by decide +kernel)
  L := by
    intro j
    have h := f.lower.changed (7-↑u) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded (w : Word) : (f.sender w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk 11 1).testBit (1+i.val))=Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←f.top.run 1 (1+i.val)]
  change frame f.row 1 (7-↑u+1+↑i.val)=_
  apply congrArg (frame f.row 1)
  omega

theorem observed (w : Word) :
    Halts CTS.next goal.marked (CTS.initial prog w) ↔
      ∃ m, (f.sender w).RawReport (Fast.shape prog) 1 m 0 :=
  (f.sender w).rawObserver (p:=goal) (w:=w) (f.loaded w) rfl

theorem short (i : Int) (h : 10-↑u<i) : f.row i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=7-↑u+↑j := ⟨(i-(7-↑u)).toNat,by omega⟩
  rw [f.top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 11<2^4)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Frame

def width (s : Deck) (k : Nat) := (10-↑k-bottom s k).toNat
def encode (t : Word → Nat) (f : ∀ w : Word, Frame s (t w)) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := bottom s (t w)+1
  data w := List.ofFn fun i : Fin (width s (t w)) =>
    (f w).row (bottom s (t w)+1+↑i.val)

theorem placed (t : Word → Nat) (f : ∀ w : Word, Frame s (t w)) (w : Word) :
    (encode t f).row w=(f w).row := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  by_cases h : i≤bottom s (t w)
  · rw [if_pos (by omega),wall_read]
    have p := (f w).lower (bottom s (t w)+1-i-1).toNat
    rw [show bottom s (t w)-↑(bottom s (t w)+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show bottom s (t w)+1+↑(i-(bottom s (t w)+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [(f w).short i (by omega)]
  exact (show ∀ k : Nat, (⟨[false],by decide⟩:Period).read k=false by intro k;simp [Period.read]) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
