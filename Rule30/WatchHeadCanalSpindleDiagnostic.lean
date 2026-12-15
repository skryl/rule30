import Rule30.WatchHeadCanalSpindleSource
import Rule30.WatchHeadCanalSpindleEdit

/-! The physical tap polarity need not equal the decoded symbol.
Every edit below is at the exact address of an operating head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Motion.Vault (Ray.walk)
open Compass.Pulse (Word)

structure Seen (s : Case) (i r : Nat) (symbol value : Bool) : Prop where
  address : (sender s).tap (i+1)=1+↑r
  head : ∃w,(current s i).tape=symbol::w
  parsed : Binary.parse (sender s) 2 ((sender s).row (atAge s i)) i (current s i).tape=true
  bit : run (start s) (tick s i) (1+↑(r+tick s i:Nat))=value
  edit : Fork.cut (sender s) (i+1) (tick s i)=altered s (tick s i) r
  excluded : ∀k w,¬Binary.parse (sender s) 2
    (Fork.viewed (sender s) (i+1) (tick s i) 0) k (symbol::w)=true

variable {s : Case} {i r : Nat} {symbol value : Bool}

theorem cut (s : Case) (i r d : Nat) (a : (sender s).tap i=1+↑r) :
    Fork.cut (sender s) i d=altered s d r := by
  rw [Fork.cut,altered,a,show 1+↑r+↑d=(1:Int)+↑(r+d:Nat) by omega];rfl

theorem observe (l : Flare.Focus.Path.live program (tape s) (i+1))
    (a : (sender s).tap (i+1)=1+↑r)
    (w : Word) (e : (current s i).tape=symbol::w)
    (p : (Ray.walk (fuel s) (tick s i)).testBit r=value) :
    Seen s i r symbol value := by
  refine ⟨a,⟨w,e⟩,(advancing s i l).2.1,?_,cut _ _ _ _ a,?_⟩
  · rw [←p,←(field s).run (tick s i) r,Ruler.frame]
    congr 1;omega
  have b : (sender s).E+atAge s i=Binary.age i (current s i).tape :=
    (Binary.reaches (c:=sender s) (k:=i) (w:=tape s) (p:=program) rfl
      (fun j h => l j (by omega))).2.1
  rw [e] at b
  exact Binary.noHead b (Fork.contrast (t:=tick s i) (d:=0) (by rw [show (sender s).P=1 by rfl,Nat.one_mul];rfl))

theorem Seen.noMark (a : Seen s i r true value) :
    ¬Binary.Mark (sender s) [2,0] 1 (Fork.viewed (sender s) (i+1) (tick s i) 0) := by
  rintro ⟨k,w,_,p⟩
  exact a.excluded k w p

def polarity : Case → Bool
  | .one true | .triple false true true | .triple true false _ => false
  | _ => true

set_option maxRecDepth 4000 in
theorem finalTap (s : Case) (h : positive s=true) :
    Seen s (command s) (ray s) true (polarity s) := by
  obtain ⟨w,e⟩ := List.head?_eq_some_iff.mp (skips s h).1.2
  apply observe (active s h) _ w e
  · cases s with
    | empty => first | decide +kernel | cases h
    | one a => cases a <;> first | decide +kernel | cases h
    | pair a b => cases a <;> cases b <;> first | decide +kernel | cases h
    | triple a b c => cases a <;> cases b <;> cases c <;> first | decide +kernel | cases h
  have a := addresses s
  cases s with
  | empty | one | pair => exact a.2.1
  | triple _ b _ =>
    cases b
    · exact a.2.2.2
    exact a.2.1

theorem physical (s : Case) (h : positive s=true) :
    let q := sender s
    let i := command s
    let t := contact s
    Binary.Mark q [2,0] 1 (q.row (atAge s i)) ∧
    run q.x t (q.tap (i+1)+↑t)=polarity s ∧
    Fork.cut q (i+1) t (q.tap (i+1)+↑t)=(!polarity s) ∧
    ¬Binary.Mark q [2,0] 1 (Fork.viewed q (i+1) t 0) ∧
    Fork.cut q (i+1) t=altered s t (ray s) ∧ Intact s t (ray s) := by
  have v := finalTap s h
  have p : run (sender s).x (contact s) ((sender s).tap (command s+1)+↑(contact s))=polarity s := by
    rw [v.address,←trueTime s h,show (1:Int)+↑(ray s)+↑(tick s (command s))=
      1+↑(ray s+tick s (command s):Nat) by omega]
    exact v.bit
  refine ⟨(Binary.marked (sender s) (p:=target)
    (advancing _ _ (active s h)).1).mp (skips s h).1,p,?_,?_,?_,veto s h⟩
  · exact (Fork.flipValue _ _ _).trans (by rw [p])
  · rw [←trueTime s h]
    exact v.noMark
  exact cut _ _ _ _ v.address

theorem succession (c : Bool) :
    Seen (mixed c) 0 33 true true ∧ Seen (mixed c) 1 32 false false ∧
    Seen (mixed c) 2 30 c true ∧ Seen (mixed c) 3 29 true false := by
  have l : Flare.Focus.Path.live program (tape (mixed c)) 4 := active (mixed c) rfl
  exact ⟨observe (fun j h => l j (by omega)) (addresses _).1 [false,c] rfl
      (by cases c <;> decide +kernel),
    observe (fun j h => l j (by omega)) (addresses _).2.1 [c,true,false] rfl
      (by cases c <;> decide +kernel),
    observe (fun j h => l j (by omega)) (addresses _).2.2.1 [true,false] rfl
      (by cases c <;> decide +kernel),finalTap (mixed c) rfl⟩

theorem equalPins (c : Bool) :
    let x := start (mixed c)
    x 34=true ∧ run x 65 98=false ∧ run x 71 102=true ∧ run x 83 113=false := by
  have h := succession c
  refine ⟨?_,?_,?_,?_⟩
  · have p := h.1.bit
    rw [(timing c).1] at p
    exact p
  · have p := h.2.1.bit
    rw [(timing c).2.1] at p
    exact p
  · have p := h.2.2.1.bit
    rw [(timing c).2.2.1] at p
    exact p
  have u := (field (mixed c)).run 83 29
  have v : (Ray.walk (fuel (mixed c)) 83).testBit 29=false :=
    by cases c <;> decide +kernel
  exact u.trans v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
