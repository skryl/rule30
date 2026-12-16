import Rule30.ForwardLoomBeamFork
import Rule30.ForwardLoomSelvedgeSource

/-! The editable contact is the fourth bit of a generated
record, at any age before service. The remaining orders are
untouched. The edit changes the continuing word Y into Z. -/
namespace Rule30.ForwardLoom.Beam.Tag
open HiddenTile.Holly (Phase Held)
open HiddenTile.Holly.Home.Nine
open Selvedge.Tag (amount data point empty)
open Bobbin (entry program span pads halt stride)

def age (d l : Nat) := span d+l
def visit (d l : Nat) := 2+7*age d l
def writeAt (d l : Nat) := point (age d l)
def changed (d m l : Nat) := target (data d m true) (writeAt d l)

variable {x y : Row} {d m l k : Nat}

theorem time (d l : Nat) : writeAt d l=period*visit d l := by
  unfold writeAt Selvedge.Tag.point visit period stride
  omega

theorem bounded (d m : Nat) (b : Bool) : Bounded (data d m b) :=
  fun j h => (Selvedge.Tag.patch _ _ _).2.1 j (by omega)

theorem silent (d m : Nat) : Silent (program d) (entry true) (amount m) := by
  intro j _ a
  obtain ⟨_,_,h,_⟩ := (Selvedge.Tag.enabled _ _ _).mp a
  contradiction

theorem edit (g : Held x y 3) : x 7=false ∧ Held (invert x 7) y 0 := by
  constructor
  · exact (g.word 7 (by decide)).symm
  constructor
  · intro j l
    rw [invert,if_neg (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(HiddenTile.Holly.data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then !(HiddenTile.Holly.data 3).testBit r.val else
        (HiddenTile.Holly.data 3).testBit r.val) := by decide
  rw [invert,e ⟨j,h⟩]
  rw [g.word j (by change j<10;omega)]

theorem limits (h : age d l<m) :
    visit d l<amount m ∧ visit d l≤Selvedge.count (amount m) := by
  have := Selvedge.fits (amount m)
  unfold visit amount at *
  omega

theorem turns (a : l≤pads d) (h : age d l<m) :
    run (data d m true) (writeAt d l) 7=false ∧
    Suffix (changed d m l) (program d) (entry false) (amount m) (visit d l) := by
  have q := limits h
  have e (b : Bool) : state (Selvedge.quiet (program d) (amount m)) 0
      (entry b) (visit d l)=(if b then 3 else 0) := by
    rw [Selvedge.kept _ _ _ _ (by omega),visit,Bobbin.runAfter,Bobbin.computed,age,
      Bobbin.lap,Bobbin.early (by cases b <;> decide) (by unfold span;omega)]
    cases b <;> rfl
  have z := (Selvedge.Tag.starts d m true).atTick (visit d l) q.2
  rw [orbit,←time,e] at z
  rw [Suffix,e]
  exact edit z

theorem gap (a : l≤pads d) (h : age d l<m) (u : Fin 10) :
    run (changed d m l) (700+u.val) sensor=false := by
  rw [(turns a h).2.compare (Selvedge.Tag.starts d m false) (limits h).2]
  exact (Selvedge.Tag.starts d m false).blank _ (limits h).2 _

theorem hears (a : l≤pads d) (h : age d l<m) (s : Nat) :
    found (changed d m l) s ↔ empty d m false (writeAt d l+s) := by
  rw [(turns a h).2.hears (Selvedge.Tag.starts d m false) (limits h).2,
    Selvedge.Tag.startsAt,time]

theorem warns (a : l≤pads d) (h : age d l<m) (s : Nat) :
    detector.fires (run (changed d m l) s) ↔ empty d m false (writeAt d l+s) := by
  refine ⟨fun c => (hears a h s).mp (confirmed c),?_⟩
  rw [←Selvedge.Tag.startsAt,time]
  rintro ⟨k,b,e,c⟩
  have u : visit d l≤k := by unfold anchor period at *;omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [show s=anchor j by unfold anchor period at *;omega]
  exact (turns a h).2.send j b c

theorem value (a : l≤pads d) (h : age d l<m) (b : l≤k) (z : k≤pads d) (e : age d k≤m) :
    run (changed d m l) (writeAt d k-writeAt d l) 7=true := by
  have u : visit d l≤visit d k := by unfold visit age;omega
  obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le u
  have q : visit d k≤amount m := by unfold visit amount;omega
  have q' := Nat.le_trans q (Selvedge.fits _)
  rw [time,time,v,Nat.mul_add,Nat.add_sub_cancel_left]
  have g := (turns a h).2.shift j (by omega)
  rw [Suffix,←v,Selvedge.kept _ _ _ _ q,visit,Bobbin.runAfter,Bobbin.computed,age,
    Bobbin.lap,Bobbin.early (by decide) (by unfold span;omega)] at g
  exact (g.word 7 (by decide)).symm

end Rule30.ForwardLoom.Beam.Tag
