import Rule30.ForwardLoomRecordHistory

/-! The common strobe is a weighted sum of raw single-frame
contributions. The weighting works for arbitrary suffixes, including
additional E frames. It needs no source state computations. -/
namespace Rule30.SparseTag.Record
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate

def weights (w : Nat) (f : Token → Nat) : Line → Nat
  | [] => 0
  | a::xs => f a+2^w*weights w f xs

def first : Token → Nat
  | some true => 2513173629220
  | some false => 2513169434932
  | none => 2515316918564

def last : Token → Nat
  | some true => 1198374
  | some false => 1198388
  | none => 1199396

def schedule (N : Nat) (xs : Line) :=
  2^(Duel.address N)*(2343+2^12*weights 21 last xs)-
    (2515316918565+2^42*weights 42 first xs)

theorem packed (xs : Line) :
    digit (inputs xs)=weights 42 first xs ∧ digit (stream xs)=weights 21 last xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    have f : digit (frame a)=first a ∧ (frame a).length=14 ∧
        digit (token a)=last a ∧ (token a).length=7 := by
      cases a with
      | none => decide
      | some b => cases b <;> decide
    rw [show inputs (a::xs)=frame a++inputs xs from rfl,
      show stream (a::xs)=token a++stream xs from rfl,concatenate,concatenate,
      f.1,f.2.1,f.2.2.1,f.2.2.2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem strobe (N : Nat) (xs : Line) : schedule N xs=
    launch (Duel.address N) ([true,false,false,false]++stream xs)-
      launch 0 (frame none++inputs xs) := by
  rw [formula,formula,concatenate,concatenate,(packed xs).1,(packed xs).2,schedule]
  change _=2^(Duel.address N)*(2342+2^12*weights 21 last xs+1)-
    2^0*(2515316918564+2^42*weights 42 first xs+1)
  rw [show 2342+2^12*weights 21 last xs+1=2343+2^12*weights 21 last xs by omega]
  omega

theorem fixed (xs : Bits) : age xs=schedule (size xs) (closed xs) := by
  rw [strobe,age,payload,if_pos rfl,List.append_nil,entry,split]
  rfl

end Rule30.SparseTag.Record
