import Rule30.TwoSixValveNativeLoad

/-!
No extra trigger bits are added to the source. Any powers of
two and three leave a leading base-six digit below five.
-/
namespace Rule30.Two.Six.Valve.Native
open Ruler (frame)

def program : Ray.Table 0 := fun _ => .decY 0 0
def state (x y : Nat) : Ray.State 0 := ⟨0,x,y⟩
def payload (x y : Nat) := Log.input program (state x y)
def board (x y : Nat) := Loader.seed (payload x y)

theorem range (x y : Nat) : digit (Prime.pack x y) 0<5 := by
  obtain ⟨u,v⟩ := Six.first x y
  by_cases b : x=0 ∧ y=0
  · rw [b.1,b.2];decide
  have c : digit (Prime.pack x y) 0<6 := by rw [low];omega
  omega

def leading (x y : Nat) : Digit := ⟨_,range x y⟩

theorem tests (x y : Nat) :
    decide ((leading x y).val%2=1)=decide (x=0) ∧
    decide ((leading x y).val%3≠0)=decide (y=0) := by
  obtain ⟨u,v⟩ := Six.first x y
  unfold leading
  constructor <;> apply decide_eq_decide.mpr <;> simp only <;> omega

private def short (d : Digit) := List.ofFn fun j : Fin 6 =>
  ([6,d.val][j.val/3]?.getD 7).testBit (j.val%3)

private theorem written (d : Digit) : key d=Log.table program ++ short d := by
  decide +revert +kernel

theorem begins (d : Digit) (w : List Nat) :
    key d<+:Log.bits (Log.table program) ([6,d.val]++w) := by
  let u := [6,d.val]
  let z := List.ofFn (fun j : Fin (3*((u++w).length+1)) =>
    ((u++w)[j.val/3]?.getD 7).testBit (j.val%3))
  have m : short d<+:z := by
    apply List.prefix_iff_eq_take.mpr
    have l : (short d).length=6 := List.length_ofFn
    rw [l]
    apply List.ext_getElem
    · rw [l,List.length_take_of_le (by simp [z,u])]
    intro i a b
    have r : i/3<u.length := by unfold u;simp;omega
    simp only [List.getElem_take,z,short,List.getElem_ofFn,List.getElem?_append_left r]
    rfl
  rw [written]
  change Log.table program ++ short d<+:Log.table program ++ z
  obtain ⟨v,t⟩ := m
  exact ⟨v,by rw [List.append_assoc,t]⟩

theorem encodes (x y : Nat) : key (leading x y)<+:payload x y := by
  have len := width x y
  have val := congrFun (initial x y) 0
  change _<+:Log.bits (Log.table program) ([6]++input x y)
  cases e : input x y with
  | nil => simp [e] at len
  | cons n xs =>
    rw [e] at val
    have a : n=(leading x y).val := val
    rw [a];exact begins _ xs

theorem loaded {x y : Nat} {u : Track.Machine 0}
    (r : Track.Reach (board x y) program (state x y) 0 u) :
    Shows (frame (board x y).row u.port.now) (word (leading x y)) := by
  cases r with
  | initial e => exact prime (encodes x y) e

end Rule30.Two.Six.Valve.Native
