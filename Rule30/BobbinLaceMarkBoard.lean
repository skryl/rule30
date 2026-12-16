import Rule30.BobbinLaceMarkHead

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Match to the real Bobbin command at a common index and
with an upper bound common to *both* tape lengths. -/
open QueueVeto.Compare (Board)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare.Focus.Path (live)

def width (n : Nat) := 40*n+31
def board (u : Pairs) (k : Nat) : Board where
  ps := u
  index := index u.length
  width := width u.length
  k := k
  room := by unfold index;omega

variable (u : Pairs) (k : Nat)

theorem agrees : QueueVeto.Compare.same u=true ↔ same u := by
  induction u with
  | nil => exact iff_of_true rfl rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    rw [same] at ih ⊢
    simp [QueueVeto.Compare.same,ih]

theorem length : (line source (input u) (index u.length)).length+5*errors u =
    width u.length + (!QueueVeto.Compare.same u).toNat := by
  have h : rest.length=22 := rfl
  have b := (bound u).1
  have d := (block3 u).2
  cases e : QueueVeto.Compare.same u
  · have l := mt (agrees u).mpr (by rw [e];decide)
    rw [earlier u l,List.length_cons,List.length_append,List.length_replicate,
      List.length_append,back,List.length_append,h,width]
    simp only [List.length_cons,List.length_nil,Bool.not_false,Bool.toNat_true]
    omega
  have l := (agrees u).mp e
  have := (bound u).2.mpr l
  rw [arrived u l,List.length_cons,margin,List.length_append,List.length_replicate,
     back,List.length_append,h,width]
  simp only [Bool.not_true,Bool.toNat_false]
  omega

theorem head : ∃v, line source (input u) (index u.length)=QueueVeto.Compare.same u::v := by
  cases e : QueueVeto.Compare.same u
  · rw [earlier u (mt (agrees u).mpr (by rw [e];decide))]
    exact ⟨_,rfl⟩
  rw [arrived u ((agrees u).mp e)]
  exact ⟨_,rfl⟩

theorem active : Queue.Flare.Focus.Path.live QueueVeto.Bobbin.program (input u) (index u.length+1) := by
  intro i l e
  have g := Bobbin.blank (input u) i (index u.length-i) e
  rw [Nat.add_sub_of_le (by omega)] at g
  obtain ⟨v,h⟩ := head u
  rw [h] at g
  cases g

theorem matchesAt : (board u k).Matches (input u) := by
  refine ⟨active u,head u,?_⟩
  change (line source (input u) (index u.length)).length≤width u.length
  have e := length u
  cases h : QueueVeto.Compare.same u
  · have b := mt (bound u).2.mp (mt (agrees u).mpr (by rw [h];decide))
    rw [h,Bool.not_false,Bool.toNat_true] at e
    omega
  rw [h,Bool.not_true,Bool.toNat_false] at e
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
