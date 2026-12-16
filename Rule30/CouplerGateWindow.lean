import Rule30.CouplerGateChunk

/-! Internal aligned Y-to-X transitions are impossible inside
one sweep. The ordinary command index distinguishes the two
halves without a generation counter. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def epoch (P u : Word) (k : Nat) := (machine P).state (false,u) k
def date (P u : Word) (k : Nat) := clock (table P) (false,u) k

theorem outside {P : Word} {s : Weave.State} (g : P≠[]) (e : s.2≠[])
    {i : Nat} (h : i%4=0) (l : i<(chunk P s).length) (p : pair (chunk P s) (i+2)) :
    i+12≤(chunk P s).length ∧
    (i+12<(chunk P s).length → ¬pair (chunk P s) (i+12)) := by
  rw [chunk] at l p ⊢
  rw [List.length_append] at l ⊢
  have r := Weave.length s.2
  have u := taggedSecond g e
  by_cases t : i<(Weave.input s.2).length
  · rw [initial _ _ (by omega)] at p
    exact False.elim (noY _ _ h t p)
  let k := i-(Weave.input s.2).length
  have z : i=(Weave.input s.2).length+k := by unfold k;omega
  rw [z,Nat.add_assoc,skip] at p
  have c := u.late k (by omega) (by omega) p
  constructor
  · omega
  intro d
  rw [z,Nat.add_assoc,skip]
  exact u.dark _ (by omega) (by omega)

theorem size (P : Word) (s : Weave.State) :
    (chunk P s).length=Weave.cost (table P) s := by
  rw [chunk,List.length_append,Weave.length];rfl

theorem duration (P u : Word) (k : Nat) :
    date P u (k+1)=date P u k+(chunk P (epoch P u k)).length := by
  rw [date,clock,table,Machine.simulated,size];rfl

theorem pieceLength (v : Word) : (piece v).length=8*v.length+4 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [more,List.length_append,ih,show (Y b).length=8 by cases b <;> rfl,List.length_cons]
    omega

theorem costMod (P : Word) (p : Bool) (v : Word) :
    (second P (p,v)).length%8=(4*v.length)%8 := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [split,List.length_append,pieceLength,List.length_cons];omega

theorem update (P : Word) (s : Weave.State) (i : Nat) (h : i%8=4*s.1.toNat) :
    (i+(chunk P s).length)%8=4*((machine P).turn s).1.toNat := by
  obtain ⟨p,v⟩ := s
  rw [chunk,List.length_append,Weave.length]
  have y := costMod P p v
  dsimp only at h ⊢
  cases p
  · rw [Track.halve]
    simp only [Bool.toNat_false] at h
    by_cases t : v.length%2=1 <;> simp [t] <;> omega
  rw [Track.substitute]
  simp only [Bool.toNat_true] at h
  by_cases t : v.length%2=0 <;> simp [t] <;> omega

theorem residue (P u : Word) (k : Nat) : date P u k%8=4*(epoch P u k).1.toNat := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [duration]
    exact update _ _ _ ih

end Rule30.Coupler.Gate
