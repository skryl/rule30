import Rule30.TrackSignalLow

/-! The low twenty body bits leave just two possibilities. A suffix of
the intermediate generation followed by newly generated X-records cannot
realize the longer possibility. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Binary (body bounds injective appended)
open Weave (Script middle record input letter)
open scoped List
set_option Elab.async false
set_option maxRecDepth 2048

def ten : Word := true::List.replicate 9 false

theorem ten_body : body ten=1024 := by decide

theorem pattern {w : Word} (h : body w%2^20=1024) :
    w=ten ∨ ten++ten <+: w := by
  by_cases d : w.length<20
  · have b := Nat.le_trans (bounds w).2 (Nat.pow_le_pow_right (by decide) d)
    left
    apply injective
    rw [ten_body,←h]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  right
  have e : (w.take 20).length=20 := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have b := bounds (w.take 20)
  rw [e] at b
  have a := appended (w.take 20) (w.drop 20)
  rw [e,List.take_append_drop] at a
  have p : w.take 20=ten++ten := by
    apply injective
    rw [appended,ten_body,show ten.length=10 by rfl]
    omega
  rw [←p]
  exact List.take_prefix _ _

theorem high_of_body {w : Word} (h : body w%2^20=1024) :
    w.head?=some true := by
  rcases pattern h with rfl|⟨v,rfl⟩ <;> rfl

theorem single (b : Bool) (s : Script) (w : Word) :
    ¬ (ten++ten <+: true::(List.replicate (5-b.toNat) false ++ middle s ++ input w)) := by
  match s with
  | [] =>
    cases w with
    | nil => cases b <;> decide
    | cons x w =>
      cases b <;> cases x <;>
        simp [ten,middle,input,letter,List.replicate_succ,List.cons_prefix_cons]
  | some x::s =>
    cases b <;> cases x <;>
      simp [ten,middle,record,List.replicate_succ,List.cons_prefix_cons]
  | none::some x::s =>
    cases b <;> cases x <;>
      simp [ten,middle,record,List.replicate_succ,List.cons_prefix_cons]
  | none::none::s =>
    cases b <;> simp [ten,middle,record,List.replicate_succ,List.cons_prefix_cons]
  | [none] =>
    cases w with
    | nil => cases b <;> decide
    | cons x w =>
      cases w with
      | nil => cases b <;> cases x <;> decide
      | cons y w =>
        cases b <;> cases x <;> cases y <;>
          simp [ten,middle,record,input,letter,List.replicate_succ,List.cons_prefix_cons]

end Rule30.DoubleRelay.Bobbin.Track.Timing
