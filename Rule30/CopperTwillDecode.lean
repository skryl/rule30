import Rule30.CopperTwillSlot

/-! Read only predetermined output cells and concatenate occupied slots. The resulting word is exactly one full controller step. A single carry edit yields the alternate global decision. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open DoubleRelay.Bobbin
variable {α : Type}

def collect : Nat → (Nat → Option α) → List α
  | 0,_ => []
  | n+1,f => (f 0).toList++collect n (fun i => f (i+1))

theorem collectSpec (n : Nat) (f : Nat → Option α) (w : List α)
    (l : w.length≤n) (h : ∀i,i<n → f i=w[i]?) : collect n f=w := by
  induction n generalizing f w with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : w.length=0)];rfl
  | succ n ih =>
    rw [collect,h 0 (by omega)]
    cases w with
    | nil =>
      rw [ih _ [] (by simp) (fun i b => by rw [h _ (by omega)];rfl)];rfl
    | cons x xs =>
      rw [List.length_cons] at l
      rw [ih _ xs (by omega) (fun i b => by rw [h _ (by omega)];rfl)];rfl

variable (a : Track.Alphabet α) (c : Track.Controller α)

def readSlot (n : Nat) (r : Nat → Row) (i : Nat) :=
  collect (a.maxOutput c) (decode a c n r i)
def extract (n : Nat) (r : Nat → Row) :=
  (collect n (fun i => some (readSlot a c n r i))).flatten

theorem bound (q : Bool) (x : α) : (send c q x).length≤a.maxOutput c := by
  rw [send]
  split
  · simp
  exact (a.maxOutput_le c).mp (Nat.le_refl _) q x

theorem complete (u : List α) (x : α) (v : List α) (e : Bool) :
    let w := u++x::v
    (frames c w e)[u.length]?=some (readSlot a c w.length (trace a c w e) u.length) := by
  dsimp only
  rw [frames,selected]
  symm
  exact congrArg some (collectSpec _ _ _ (bound a c _ _) (fun i h => identified a c u x v e h))

theorem sequence (w : List α) (e : Bool) :
    extract a c w.length (trace a c w e)=(frames c w e).flatten := by
  rw [extract]
  apply congrArg List.flatten
  apply collectSpec
  · rw [frames,places];exact Nat.le_refl _
  intro i h
  have g := complete a c (w.take i) w[i] (w.drop (i+1)) e
  dsimp only at g
  rw [List.getElem_cons_drop_succ_eq_drop,List.take_append_drop,
    List.length_take,Nat.min_eq_left (by omega)] at g
  exact g.symm

theorem ordinary (w : List α) (h : Track.Ready c w) :
    extract a c w.length (run (row (plan a c) w))=Track.step c w :=
  (sequence a c w false).trans (step c w h)

theorem changed (w : List α) :
    let p := plan a c
    let r := Skein.altered (row p w) (tick (w.length+1))
      (place (width p w.length) (w.length+1)+4)
    extract a c w.length r=(slots c (!acc (gather c) w) w).flatten := by
  have g := sequence a c w true
  rw [frames,Bool.xor_true] at g
  unfold trace path running at g
  rw [if_pos rfl,marked,total] at g
  exact g

end Rule30.Copper.Twill
