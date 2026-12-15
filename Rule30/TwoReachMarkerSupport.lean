import Rule30.TwoReachMarkerSignal
import Rule30.TwoReachDwellTail

/-!
Both input styles have an effective finite installation. In the
separated layout each initial site uses at most one operand. The
two inputs have positive copies at disjoint distinguished sites.
-/
namespace Rule30.Two.Reach.Marker
open Feedback.Five
open Feedback.Five.Serial (Input)
open First

def base (x y : Nat) := 5*(max x y)+6
def radius (a : Bool) (x y : Nat) :=
  if a then 57*Serial.position (base x y) else 939+633*base x y
def extent (a : Bool) (x y : Nat) := Resident.reach (radius a x y)
def install (a v : Bool) (x y : Nat) : Encoding :=
  Feedback.patch Feedback.period (fun _ => -↑(extent a x y))
    (fun _ => extent a x y+8) (fun _ => board a v x y)

theorem silent (x y : Nat) : Resident.Silent (stream x y) (base x y) := by
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  rw [high] at h
  unfold base at hj
  omega

theorem exterior (a v : Bool) (x y : Nat) :
    Resident.Exterior (board a v x y) (radius a x y) := by
  intro i hi
  cases a
  · have u := Resident.silent_tail (silent x y) i hi
    rw [board,input,if_neg (by decide),Dense.row,if_pos (by omega)]
    rw [Dense.row,if_pos (by omega)] at u
    exact u
  have neg : i<0 := by omega
  have e : base x y≤Serial.index i := by
    apply Nat.le_of_not_lt
    intro no
    have g := Serial.monotone (show Serial.index i+1≤base x y by omega)
    have f := (Serial.located neg).1
    simp only [radius,if_true] at hi
    omega
  rw [board,input,if_pos rfl,Serial.start,if_pos neg,Serial.tape,silent x y _ e]
  simp

theorem fits (a v : Bool) (x y : Nat) : (install a v x y).row []=board a v x y := by
  apply Feedback.patched
  · intro i hi
    change i < -↑(extent a x y) at hi
    have h : radius a x y≤extent a x y := by unfold extent Resident.reach;omega
    rw [exterior a v x y i (by omega),Dwell.profile,
      if_pos (by unfold extent Resident.reach at hi;omega),
      Recurrent.ground,if_pos (by unfold extent Resident.reach at hi;omega)]
    simp only [Period.read,Feedback.period,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,extent,Resident.reach]
    congr 1
    unfold extent Resident.reach at hi
    omega
  intro i hi
  change -↑(extent a x y)+↑(extent a x y+8:Nat)≤i at hi
  cases a <;> simp [board,input,Dense.row,Serial.start,
    show ¬i<0 by omega,show ¬i<8 by omega]

def address (j : Nat) := Serial.site (Serial.position j)

theorem raw (v : Bool) (x y j : Nat) : board true v x y (address j)=stream x y j := by
  rw [board,input,if_pos rfl,address,Serial.start,if_pos (by unfold Serial.site;omega),
    Serial.positive]

theorem unary (v : Bool) (x y n : Nat) :
    board true v x y (address (5*n+4))=decide (n=x) ∧
    board true v x y (address (5*n+5))=decide (n=y) := by
  rw [raw,raw]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [high,decide_eq_true_eq] <;> omega

def Independent (f : Nat → Nat → Bool) :=
  (∀ x y z, f x y=f x z) ∨ (∀ y x z, f x y=f z y)

theorem stream_independent (j : Nat) : Independent (fun x y => stream x y j) := by
  by_cases h : j%5=4
  · left
    intro x y z
    apply Bool.eq_iff_iff.mpr
    rw [high,high]
    omega
  right
  intro y x z
  apply Bool.eq_iff_iff.mpr
  rw [high,high]
  omega

theorem independent (v : Bool) (i : Int) : Independent (fun x y => board true v x y i) := by
  simp only [board,input,if_true,Serial.start,Serial.tape]
  rcases stream_independent (Serial.index i) with h|h
  · left
    intro x y z
    dsimp only at h ⊢
    rw [h x y z]
  right
  intro y x z
  dsimp only at h ⊢
  rw [h y x z]

end Rule30.Two.Reach.Marker
