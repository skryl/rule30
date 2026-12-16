import Rule30.DoubleRelayBobbinTrackLocatorProbe

/-! Authentication of any proposed word by a fixed sparse set of ordinary readings. The number of sites does not grow with the word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Probe
open Queue (limit)
open Queue.Diagonal (column date Column)

/-- The proposed tape supplies every query address in advance. The last
query checks for an end marker. -/
def passes (p : CTS.Program) (g : Nat) (C : Column) (u : Word) : Bool :=
  (List.range (u.length+1)).all fun i => get p g C (u.take i)==u[i]?

def covers (p : CTS.Program) (g : Nat) (u : Word) (C D : Column) :=
  ∀i≤u.length,∀d : Nat,1≤d → d≤2 →
    C (due p g (u.take i) d)=D (due p g (u.take i) d)

variable {p : CTS.Program} {g : Nat} {u w : Word} {C D : Column}

theorem queries :
    passes p g C u=true ↔ ∀i≤u.length,get p g C (u.take i)=u[i]? := by
  simp [passes,Nat.lt_succ_iff]

theorem sparse (h : covers p g u C D) : passes p g C u=passes p g D u := by
  apply Bool.eq_iff_iff.mpr
  rw [queries,queries]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  rw [get,get,seen,seen,seen,seen]
  rw [h i l 1 (by decide) (by decide),h i l 2 (by decide) (by decide)]

theorem self (p : CTS.Program) (g : Nat) (w : Word) (i : Nat) :
    get p g (column (field p g w)) (w.take i)=w[i]? := by
  have e := symbol p g (w.take i) (w.drop i)
  rw [List.take_append_drop,List.head?_drop] at e
  exact e

theorem authenticated :
    passes p g (column (field p g w)) u=true ↔ u=w := by
  rw [queries]
  constructor
  · intro h
    have eq (i : Nat) (l : i≤u.length) : u.take i=w.take i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have e := ih (by omega)
        have a := h i (by omega)
        rw [e,self] at a
        rw [List.take_add_one,List.take_add_one,e,a]
    have e := eq u.length (Nat.le_refl _)
    have z := h u.length (Nat.le_refl _)
    rw [e,self,show u[u.length]?=none by simp,List.getElem?_eq_none_iff] at z
    rwa [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le z] at e
  rintro rfl i _
  exact self ..

theorem last (p : CTS.Program) (g : Nat) (u : Word)
    {i d : Nat} (l : i≤u.length) (e : d≤2) :
    due p g (u.take i) d≤due p g u 2 := by
  apply Nat.add_le_add_left
  have h : limit 0 (u.take i)+d≤limit 0 u+2 := by
    rw [limit,limit,List.length_take]
    omega
  rcases Nat.lt_or_eq_of_le h with a|a
  · exact Nat.le_of_lt (Queue.Diagonal.rising p a)
  rw [a]
  exact Nat.le_refl _

theorem window (e : ∀t≤due p g u 2,C t=D t) :
    passes p g C u=passes p g D u :=
  sparse (fun _ l _ _ d => e _ (last p g u l d))

end Probe

end Rule30.DoubleRelay.Bobbin.Track.Locator
