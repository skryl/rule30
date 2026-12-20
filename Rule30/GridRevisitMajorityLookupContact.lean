import Rule30.GridRevisitMajorityLookupEdge

/-!
A single changed cell, five ticks into the selected marker, reverses the selected operand for the next combination. The independent second pin and every subsequent command stay installed.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}

open Ripple (history)
namespace Edge

def first (b : Bool) := (digits (if b then "20021" else "20020")).reverse
def live (b : Bool) := digits (if b then "2200020" else "201222121")
def ahead := (digits "20021").reverse
def remaining (b : Bool) := (digits (if b then "2201220" else "2201220200212201220")).reverse
def flipped (b : Bool) := Repeat.manyBits (first b) (Field.raw true) ^^^ 1
def press (x : Tape) (n : Nat) (b : Bool) := RingScan.replace (steps x 5) n b

theorem historyFive (h : Future x n (wide b)) :
    trace (steps x 5) n 5=first b ∧ Future (steps x 5) n (live b) := by
  cases b
  · exact Live.split (x:=x) (n:=n) (u:=first false) (a:=live false) h
  · exact Live.split (x:=x) (n:=n) (u:=first true) (a:=live true) h

theorem ready (hn : 2≤n) (d : drop x n=load true a s) :
    drop (steps x 5) (n+20)=fillTrace ahead (back a s) := by
  rw [split] at d
  obtain ⟨w,t⟩ := Stage.unpack d
  have f : trace (steps x 5) (n+20) 5=ahead := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at w ⊢
    exact free_ok (Range.inside (l:=18) w)
      (by decide +kernel : free 18 (Range.pack (Field.raw true) 18) ahead.reverse=true)
  rw [Repeat.before,f,t]

theorem window (h : Future x n (wide b)) (d : drop x n=load true a s) :
    Window (press x n (!b)) n 20 (flipped b).testBit := by
  rw [split] at d
  have w : ∀j<20,drop x n j=(Field.raw true).testBit j := fun _ l=>(congrFun d _).trans (if_pos l)
  have e (b : Bool) (i : Fin 20) :
      (if i.val=0 then !b else (Repeat.manyBits (first b) (Field.raw true)).testBit i.val)=
        (flipped b).testBit i.val := by decide +revert +kernel
  intro i l
  simp only [press,RingScan.replace,show (n+i=n)=(i=0) by simp]
  change (if i=0 then !b else drop (steps x 5) n i)=_
  rw [Repeat.before,(historyFive h).1,fillLocalMany w _ i l,Repeat.many_ok]
  exact e b ⟨i,l⟩

theorem rebound (hn : 2≤n) (h : Future x n (wide b)) (d : drop x n=load true a s) :
    let y := steps (press x n (!b)) (12*lag b-5)
    Mark y (n+20) (reply b) ∧ drop y (n+20)=fillTrace (stack (lag b)) (back a s) := by
  have g : ∀j<n,steps x 5 j=press x n (!b) j := by
    intro j hj
    simp [press,RingScan.replace,show j≠n by omega]
  have cert : examine 18 (flipped b) (trace (press x n (!b)) n 4) (live b)
      ((remaining b).reverse++reply b)=true := by
    rw [Field.past_irrelevant (show 4≤(live b).length by cases b <;> decide) _ _ _ []]
    cases b <;> decide +kernel
  have f := examine_ok (l:=18) hn (window h d) rfl
    (Race.Guard.agree hn (historyFive h).2 g) cert
  obtain ⟨q,j⟩ := Live.split f
  have t : drop (press x n (!b)) (n+20)=fillTrace ahead (back a s) := by
    rw [←ready hn d]
    funext i
    simp [drop,press,RingScan.replace,show n+20+i≠n by omega]
  have l : (remaining b).length=12*lag b-5 := by cases b <;> rfl
  rw [Fifteen.At,l] at q
  rw [l] at j
  dsimp only
  refine ⟨⟨j⟩,?_⟩
  rw [Repeat.before,q,t,←fill_append]
  cases b <;> rfl

theorem altered (hn : 2≤n) (h : Future x n (wide b)) (d : drop x n=load true a s) :
    let y := steps (press x n (!b)) 163
    Mark y (n+246) (Field.register (!b || a)) ∧ drop y (n+246)=fillTrace (stack 14) s := by
  obtain ⟨u,v⟩ := rebound hn h d
  have r := receive a b
  rw [r.shift] at v
  obtain ⟨g,f⟩ := r.issue (by omega) u v
  rw [show 163=12*lag b-5+12*(14-lag b) by cases b <;> rfl,steps_add,
    show n+246=n+20+226 by omega]
  refine ⟨f,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from g,r.after v,←fill_append]
  cases b <;> rfl

end Edge
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
