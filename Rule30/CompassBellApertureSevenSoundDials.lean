import Rule30.CompassBellApertureSevenSoundMinimal

/-! A common read time for all Tide prefixes of one length.
The number of possible reference shifts is independent of
the length and contents of the prefix. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path (seed)
open SparseTag

def slots (n : Nat) := 2*Tide.stride n
def turn (p n i : Nat) := Tide.gap p n*i
def count (p n : Nat) := Tide.address p n+1
def sample (xs : Bits) (n i : Nat) :=
  let c := Focus.Path.seed Extended.prog
  c.row (Tide.entry xs n true+Tide.rank xs.length n+turn xs.length n i)
    (c.tap (count xs.length n))
def ok (xs : Bits) (n i : Nat) := sample xs n i && !sample xs n (i+1)
def dial (xs : Bits) (n : Nat) := ((List.range (slots n)).find? (ok xs n)).getD 0

variable (xs : Bits) (n : Nat)

theorem invert (i : Nat) : sample xs n (i+Tide.stride n)=(!sample xs n i) := by
  unfold sample turn count
  rw [Nat.mul_add,←Nat.add_assoc,Tide.strideEq,Fast.Clock.stride,Tide.odd]
  simp

private theorem somewhere (f : Nat → Bool) (i : Nat) (h : f i≠f 0) :
    ∃j,j<i ∧ f j≠f (j+1) := by
  induction i with
  | zero => exact False.elim (h rfl)
  | succ i ih =>
    by_cases e : f i=f (i+1)
    · obtain ⟨j,l,g⟩ := ih (e ▸ h)
      exact ⟨j,by omega,g⟩
    exact ⟨_,Nat.lt_succ_self i,e⟩

theorem available : ∃i,i<slots n ∧ ok xs n i=true := by
  have v : sample xs n (Tide.stride n)≠sample xs n 0 := by
    have h := invert xs n 0
    rw [Nat.zero_add] at h
    rw [h];simp
  obtain ⟨i,l,g⟩ := somewhere _ _ v
  unfold slots
  cases e : sample xs n i
  · rw [e] at g
    have h : sample xs n (i+1)=true := Bool.eq_not_of_ne (Ne.symm g)
    refine ⟨i+Tide.stride n,by omega,?_⟩
    rw [ok,invert,e,show i+Tide.stride n+1=i+1+Tide.stride n by omega,invert,h]
    rfl
  rw [e] at g
  refine ⟨i,by omega,?_⟩
  rw [ok,e,Bool.eq_false_iff.mpr (Ne.symm g)]
  rfl

theorem selected : dial xs n<slots n ∧ ok xs n (dial xs n)=true := by
  have h : ((List.range (slots n)).find? (ok xs n)).isSome=true := by
    obtain ⟨i,g,u⟩ := available xs n
    exact List.find?_isSome.mpr ⟨_,List.mem_range.mpr g,u⟩
  rw [dial]
  cases e : (List.range (slots n)).find? (ok xs n) with
  | none => rw [e] at h;contradiction
  | some a => exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),List.find?_some e⟩

theorem phase (b : Bool) :
    let c := Focus.age (Focus.Path.seed Extended.prog) (turn xs.length n (dial xs n))
    c.row (Tide.entry xs n b+Tide.rank xs.length n) (c.tap (count xs.length n))=b := by
  have a := (selected xs n).2
  rw [ok,Bool.and_eq_true,Bool.not_eq_true'] at a
  dsimp only
  rw [Focus.aged,Focus.location,Nat.add_comm]
  cases b
  · have g := a.2
    rw [sample,turn,Nat.mul_succ] at g
    rw [Tide.difference,show Tide.entry xs n true+Tide.gap xs.length n+Tide.rank xs.length n+
      turn xs.length n (dial xs n)=Tide.entry xs n true+Tide.rank xs.length n+
        (Tide.gap xs.length n*dial xs n+Tide.gap xs.length n) by unfold turn;omega]
    exact g
  exact a.1

end Rule30.Watched.Control.Seven.Edge.Sound.Later
