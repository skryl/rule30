import Rule30.TrackSpoolSpindleWatchFixed

/-!
The source input can change without changing any part of the
waiting data, gates or inverse continuations. Every changed bit is
confined to its own original pair of adjacent sites.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open HiddenTile.Ivy.Fifo (Word)
open Reel (Plan)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem slots (w : Word) (n k : Nat) :
    padded n k (drive w k)=(Reel.padded w n).map (pilot k) := by
  rw [padded,drive,Reel.padded,List.map_append,List.map_replicate]

theorem uniform (P : Word) (n k : Nat) (D : Plan) (i r : Nat) (a b : Bool)
    (h : r<Reel.pitch P n (scale D k)) (s : r≠side P n k D+6) (t : r≠side P n k D+7) :
    cells P n k D i (pilot k a) r=cells P n k D i (pilot k b) r := by
  unfold cells
  dsimp only
  split
  · rfl
  have u := (room P n k D i).2
  have z : r-side P n k D<6 := by omega
  exact (by decide : ∀a b : Bool,∀v : Fin 6,
    (letter a).testBit v.val=(letter b).testBit v.val) a b ⟨_,z⟩

theorem support (P : Word) (n k : Nat) (D : Plan) {u v : Word} (r : Int)
    (l : u.length=v.length)
    (h : ∀i,i<u.length → u[i]?≠v[i]? →
      r≠initial P n k D i+6 ∧ r≠initial P n k D i+7) :
    bank P n k D (drive u k) r=bank P n k D (drive v k) r := by
  simp only [bank,slots,List.getElem?_map]
  split
  · rfl
  rename_i a
  let p := Reel.pitch P n (scale D k)
  let z := (r-↑(offset k)).toNat
  let i := z/p
  let d := z%p
  have b : r=↑(offset k)+↑(d+p*i:Nat) := by
    rw [show d+p*i=z from Nat.mod_add_div ..]
    unfold z
    omega
  have e : (Reel.padded u n)[i]?=(Reel.padded v n)[i]? ∨
      (i<u.length ∧ u[i]?≠v[i]?) := by
    rw [Reel.padded,Reel.padded]
    by_cases t : i<u.length
    · rw [List.getElem?_append_left t,List.getElem?_append_left (by omega)]
      by_cases g : u[i]?=v[i]?
      · exact Or.inl g
      exact Or.inr ⟨t,g⟩
    left
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),l]
  rcases e with e | ⟨q,f⟩
  · rw [show ((Reel.padded u n)[z/p]?)=(Reel.padded v n)[z/p]? from e]
  obtain ⟨s,t⟩ := h i q f
  unfold initial Reel.atLane at s t
  simp only [Int.natCast_add,Int.natCast_mul] at b
  have x := List.getElem?_eq_getElem (l:=Reel.padded u n) (i:=i) (by
    rw [Reel.padded,List.length_append];omega)
  have y := List.getElem?_eq_getElem (l:=Reel.padded v n) (i:=i) (by
    rw [Reel.padded,List.length_append];omega)
  rw [x,y]
  unfold p at b
  exact uniform P n k D i d _ _ (Nat.mod_lt _ (Reel.pitchPos ..))
    (by unfold side;omega) (by unfold side;omega)

end Rule30.TrackSpool.Spindle.Watch
