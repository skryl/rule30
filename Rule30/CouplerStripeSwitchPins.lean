import Rule30.CouplerStripeSwitchBackground

/-! Independent input sites. The first two choose a physical
destination. The other four carry the data and a program. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (Agree ray)

structure Input where
  u : Bool
  v : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool

namespace Input
variable (m : Input)

def near := m.u || m.v

def branch :=
  if m.c then
    if m.d then !(m.a && m.b) else m.a ^^ m.b
  else
    if m.d then (!m.a) && m.b else true

def answer :=
  if m.u then false else if m.v then m.a || m.b else m.branch

def gate : Nat := if m.near then 16 else 49
def stored := if m.near then m.answer else !m.answer

def output : Nat :=
  if m.near then
    if m.answer then 237 else 140
  else
    if m.answer then 57 else 93

def initial (i : Int) :=
  if i= -1 then m.u else if i=0 then m.v else
  if i=15 then m.a else if i=16 then m.b else
  if i=17 then m.c else if i=18 then m.d else background i

def row (i : Int) := if i≤49 then m.initial i else false
def Ready (x : Row) := Agree (↑m.gate) x m.initial

theorem sites : m.row (-1)=m.u ∧ m.row 0=m.v ∧ m.row 15=m.a ∧ m.row 16=m.b ∧
    m.row 17=m.c ∧ m.row 18=m.d := by
  simp [row,initial]

theorem other (i : Int) (a : i≤49)
    (b : i≠ -1) (c : i≠0) (d : i≠15) (e : i≠16) (f : i≠17) (g : i≠18) :
    m.row i=background i := by simp [row,initial,a,b,c,d,e,f,g]

theorem east (i : Int) (l : 49<i) : m.row i=false := by rw [row,if_neg (by omega)]

theorem bounds : 16≤m.gate ∧ m.gate≤49 := by unfold gate;split <;> omega

theorem prepared : m.Ready m.row := by
  intro j l
  rw [row,if_pos (by have b:=m.bounds;omega)]

theorem steady {x : Row} (h : m.Ready x) : Agree (-2) x background := by
  intro i l
  rw [h i (by omega)]
  simp [initial,show i≠ -1 by omega,show i≠0 by omega,show i≠15 by omega,
    show i≠16 by omega,show i≠17 by omega,show i≠18 by omega]
end Input

def put (w i : Nat) (v : Bool) := if w.testBit i=v then w else w ^^^ (2^i)
theorem atPut (w i : Nat) (v : Bool) (j : Nat) :
    (put w i v).testBit j=(if j=i then v else w.testBit j) := by
  by_cases e : j=i
  · subst j
    rw [if_pos rfl,put]
    split
    · assumption
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl]
    exact (show ∀a b : Bool,a≠b → (a ^^ true)=b by decide) _ _ (by assumption)
  rw [if_neg e,put]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (Ne.symm e),Bool.xor_false]

def packed (m : Input) :=
  put (put (put (put (put (put base 31 m.d) 32 m.c) 33 m.b) 34 m.a) 49 m.v) 50 m.u

theorem packedAt (m : Input) (i : Nat) (l : i<980) :
    (packed m).testBit i=m.initial (49-↑i) := by
  unfold packed Input.initial
  rw [atPut,atPut,atPut,atPut,atPut,atPut,background,
    show address (49-↑i)=i by unfold address;omega]
  simp only [show (49-(↑i:Int)= -1) ↔ i=50 by omega,
    show (49-(↑i:Int)=0) ↔ i=49 by omega,
    show (49-(↑i:Int)=15) ↔ i=34 by omega,show (49-(↑i:Int)=16) ↔ i=33 by omega,
    show (49-(↑i:Int)=17) ↔ i=32 by omega,show (49-(↑i:Int)=18) ↔ i=31 by omega]

end Rule30.WriteChain.Switch
