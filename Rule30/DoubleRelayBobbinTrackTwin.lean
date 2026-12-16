import Rule30.DoubleRelayBobbinTrackTwinRun
import Rule30.DoubleRelayBobbinTrackAlphabet

/-! Finite table addressing for the twin-bank two-counter controller. The same nine letters per label work for all initial counters and all run times. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

variable {Q : Type}

def tag : Cell Q → Nat
  | .token _ (some true) => 0
  | .token _ (some false) => 1
  | .token _ none => 2
  | .seam _ => 3
  | .held _ (some true) => 4
  | .held _ (some false) => 5
  | .held _ none => 6
  | .report _ false => 7
  | .report _ true => 8

def letter (q : Q) : Nat → Cell Q
  | 0 => .token q (some true)
  | 1 => .token q (some false)
  | 2 => .token q none
  | 3 => .seam q
  | 4 => .held q (some true)
  | 5 => .held q (some false)
  | 6 => .held q none
  | 7 => .report q false
  | _ => .report q true

theorem tag_bound (a : Cell Q) : tag a < 9 := by
  cases a with
  | token q x | held q x =>
    cases x with
    | none => simp [tag]
    | some b => cases b <;> simp [tag]
  | seam q => simp [tag]
  | report q b => cases b <;> simp [tag]

theorem letter_tag (a : Cell Q) : letter (pc a) (tag a)=a := by
  cases a with
  | token q x | held q x =>
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  | seam q => rfl
  | report q b => cases b <;> rfl

variable {n : Nat}
def idOf (a : Cell (Fin n)) := 9*(pc a).val+tag a

theorem id_bound (a : Cell (Fin n)) : idOf a < 9*n := by
  have := tag_bound a
  have := (pc a).isLt
  unfold idOf
  omega

theorem id_inj (a b : Cell (Fin n)) (h : idOf a=idOf b) : a=b := by
  unfold idOf at h
  have := tag_bound a
  have := tag_bound b
  have e : pc a=pc b := Fin.ext (by omega)
  have t : tag a=tag b := by omega
  exact (letter_tag a).symm.trans (by rw [e,t,letter_tag])

def symbols (n : Nat) : Alphabet (Cell (Fin n)) where
  n := 9*n
  id := idOf
  bound := id_bound
  inj := id_inj
  all := (List.finRange n).flatMap fun q => (List.range 9).map (letter q)
  complete x := List.mem_flatMap.mpr ⟨pc x, by simp [List.finRange],
    List.mem_map.mpr ⟨tag x,List.mem_range.mpr (tag_bound x),letter_tag x⟩⟩

theorem letters (n : Nat) : (symbols n).all.length=9*n := by
  have width (qs : List (Fin n)) :
      (qs.flatMap fun q => (List.range 9).map (letter q)).length=9*qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons]
      omega
  rw [symbols]
  simp only [width,List.length_finRange]

end Rule30.DoubleRelay.Bobbin.Track.Twin
