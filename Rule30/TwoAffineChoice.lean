import Rule30.TwoAffineSim

/-! After one increment, a live trit selects INC Y or DEC Y.
A subsequent DEC Y can distinguish the two results. -/
namespace Rule30.Two.Affine
set_option Elab.async false

namespace Choice
open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (watch clear)

def source (j : Fin 13) : Instr (Fin 13) :=
  match j.val with
  | 0 => .incY 2
  | 1 => .incY 3
  | 2 => .incY 4
  | 3 => .decY 5 5
  | 4 => .decY 6 6
  | 5 => .decY 12 7
  | 6 => .decY 8 8
  | 7 => .decY 9 9
  | 8 => .decY 10 10
  | 9 => .decY 10 11
  | 10 => .decX 0 1
  | 11 => .decX 0 0
  | _ => .halt

def keep : Update := ⟨0,1,1⟩
def debit : Update := ⟨0,0,1⟩

def plan (j : Fin 6) : Layout (Fin 13) where
  frame q :=
    let offset := match j.val with
      | 1 => 1
      | 2 => if q=0 then 2 else 0
      | 3 => if q=0 then 1 else 0
      | _ => 0
    ⟨⟨2*j.val+(if q=0 then 0 else 1),by split <;> omega⟩,⟨0,1,0⟩,⟨offset,0,1⟩⟩
  ux := if j.val=5 then debit else keep
  uy := if j.val=4 then debit else keep
  dispatch x := match j.val with
    | 2 => ⟨0,1,0,2⟩
    | 4 => ⟨0,1,0,0⟩
    | 5 => if x then ⟨0,0,0,0⟩ else ⟨1,0,1,0⟩
    | _ => ⟨0,1,0,1⟩
  guard q _ y := !(decide (j.val=3) && decide (q=1) && y)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem valid : Valid source (d:=5) plan := by decide +kernel

def start (q : State) (a b : Nat) : Config (Fin 13) :=
  ⟨if q=0 then 0 else 1,a,b⟩

theorem initial (q : State) (a b : Nat) :
    ((phase (d:=5) plan 0).frame q).atBank a b=start q a b := by
  have e : ((phase (d:=5) plan 0).frame q).pc=(if q=0 then (0:Fin 13) else 1) := by
    revert q
    decide +kernel
  simp only [start,Frame.atBank,e]
  congr 1
  · change 0+1*a+0*b=a
    simp
  · change 0+0*a+1*b=b
    simp

def input (q : State) (x y : Nat) := (code (d:=5) plan q).row (Schedule.input x y)

theorem realizes (q : State) (h : q≠2) (x y : Nat) :
    (sim valid).Rel (start q x y) (input q x y) := by
  rw [←initial]
  exact launched valid (prepared (d:=5) plan q x y) ⟨h,rfl⟩

theorem switch (x y : Nat) :
    let r := input 1 x y
    (∀ j, clear r j≠r j ↔ j= -2) ∧ (sim valid).Rel (start 0 x y) (clear r) := by
  rw [←initial]
  exact legitimate valid ⟨by decide,rfl⟩

end Choice

end Rule30.Two.Affine
