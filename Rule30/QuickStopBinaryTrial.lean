import Rule30.QuickStopBinarySimulation

/-! Two unsuccessful marked phases precede every successful one.
On the two single-writer inputs the same generated logical one
is physically high on one path and low on the other. -/
namespace Rule30.Quick.Stop.Free.Port.Pairs
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)

def early := Tape.four false true
def later := Tape.four true false
def double := Tape.four true true
def direct := Tape.five false false true

def Trial (s : Tape) (k t : Nat) (i : Int) (w : Word) (bit : Bool) :=
  let c := clock s
  stamp s k=t ∧ (current s k).tape=w ∧
    i=c.tap (k+1)+↑t ∧ run (start s) t i=bit ∧
    ∀ j v,Binary.parse c 2 (Ruler.frame (start s) t) j v=true ↔ k=j ∧ v=w

private theorem trial {s : Tape} {k t : Nat} {i : Int} {w : Word} {b : Bool}
    (h : stamp s k=t) (a : (current s k).tape=w)
    (e : (60:Int)+↑(shift k)+↑t=i) (f : (walk (word s) t).testBit (shift k)=b)
    (l : k<5) (g : Can s k) : Trial s k t i w b := by
  refine ⟨h,a,?_,?_,?_⟩
  · rw [taps s k l,e]
  · rw [←e,←f];exact (upper s).run t (shift k)
  obtain ⟨_,p,r⟩ := Binary.reaches (c:=clock s) rfl (liveTo s g)
  change (clock s).E+stamp s k=Binary.age k (current s k).tape at p
  change (current s k).tape.length≤Binary.capacity (clock s) 2 k at r
  rw [a,h] at p
  rw [a] at r
  have u : (clock s).row t=Ruler.frame (start s) t := by
    rw [Fast.Clock.row,show (clock s).P=1 from rfl,Nat.one_mul];rfl
  rw [←u]
  exact Binary.parsed (clock s) p r

theorem third (s : Tape) (h : hot s=true) :
    (∀ i<4,¬Binary.Report (clock s) [0,2] 0 i 0) ∧
    Binary.Report (clock s) [0,2] 0 4 0 ∧ stamp s 4<11*count s := by
  have a : stop s=4 := by
    cases s with
    | empty => contradiction
    | four b c => rfl
    | five b c d => cases b <;> cases c <;> cases d <;> first | contradiction | rfl
  obtain ⟨u,v,_⟩ := firstReport s
  have y := (boundary s).2.2 h
  rw [a] at u v y
  exact ⟨v,u.mp h,y⟩

theorem either (b c : Bool) :
    (alarm.eventually (start (.four b c)) ↔ b=true ∨ c=true) ∧
    (∀ d,alarm.eventually (start (.five b c d)) ↔ d=true) := by
  constructor
  · rw [eventual,hot,Bool.or_eq_true]
  intro d
  exact eventual _

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem first_path :
    Trial early 0 0 93 [false,false,false,true] false ∧
    Trial early 1 3 95 [false,false,true] false ∧
    Trial early 2 9 99 [false,true] true ∧
    Trial early 3 21 110 [true] true ∧
    Trial early 4 157 244 [true,false] true := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals exact trial (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (.inr (by decide))

theorem second_path :
    Trial later 0 0 93 [false,true,false,false] false ∧
    Trial later 1 3 95 [true,false,false] true ∧
    Trial later 2 133 223 [false,false,true,false] true ∧
    Trial later 3 145 234 [false,true,false] true ∧
    Trial later 4 169 256 [true,false] false := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals exact trial (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (.inr (by decide))

theorem both :
    Trial double 1 3 95 [true,false,true] true ∧
    Trial double 3 145 234 [true,true,false] false ∧
    Trial double 4 665 752 [true,false,true,false] false := by
  refine ⟨?_,?_,?_⟩
  all_goals exact trial (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (.inr (by decide))

theorem original : Trial direct 4 45 132 [true] true :=
  trial (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (.inr (by decide))

theorem fifth (b c d : Bool) :
    let s := Tape.five b c d
    let x := if b then (if c then 1305 else 297) else (if c then 285 else 45)
    let u := if b && c then [true,false,true,false] else if b || c then [true,false] else []
    Trial s 4 x (87+↑x) (d::u) (d ^^ (!b && c)) := by
  cases b <;> cases c <;> cases d
  all_goals exact trial (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (.inr (by decide))

end Rule30.Quick.Stop.Free.Port.Pairs
