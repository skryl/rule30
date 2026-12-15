import Rule30.WatchHeadCanalNeedleSource
import Rule30.WatchHeadCanalNeedleEdit
import Rule30.WatchHeadCanalNeedleReject

/-! The physical tap polarity need not equal the decoded symbol.
Every edit below is at the exact address of an operating head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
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
  exact Binary.noHead b (Fork.contrast (t:=tick s i) (d:=0) rfl)

theorem Seen.noMark (a : Seen s i r true value) :
    ¬Binary.Mark (sender s) [2,0] 1 (Fork.viewed (sender s) (i+1) (tick s i) 0) := by
  rintro ⟨k,w,_,p⟩
  exact a.excluded k w p

theorem finalTap (s : Case) (h : positive s=true) :
    Seen s (command s) (ray s) true true := by
  have l := active s h
  cases s with
  | empty | zero | one => cases h
  | pair a b =>
    cases a <;> cases b
    · cases h
    · exact observe l (addresses _).2.1 [] rfl (by decide +kernel)
    · exact observe l child [] rfl (by decide +kernel)
    exact observe l (addresses _).2.1 [false,true] rfl (by decide +kernel)

theorem physical (s : Case) (h : positive s=true) :
    let q := sender s
    let i := command s
    let t := contact s
    Binary.Mark q [2,0] 1 (q.row (atAge s i)) ∧
    run q.x t (q.tap (i+1)+↑t)=true ∧ Fork.cut q (i+1) t (q.tap (i+1)+↑t)=false ∧
    ¬Binary.Mark q [2,0] 1 (Fork.viewed q (i+1) t 0) ∧
    Fork.cut q (i+1) t=altered s t (ray s) ∧ Intact s t (ray s) := by
  have v := finalTap s h
  have p : run (sender s).x (contact s) ((sender s).tap (command s+1)+↑(contact s))=true := by
    rw [v.address,←trueTime s h,show (1:Int)+↑(ray s)+↑(tick s (command s))=
      1+↑(ray s+tick s (command s):Nat) by omega]
    exact v.bit
  refine ⟨(Binary.marked (sender s) (p:=target)
    (advancing _ _ (active s h)).1).mp (skips s h).1,p,?_,?_,?_,veto s h⟩
  · exact (Fork.flipValue _ _ _).trans (by rw [p];rfl)
  · rw [←trueTime s h]
    exact v.noMark
  exact cut _ _ _ _ v.address

theorem succession :
    Seen later 0 43 true true ∧ Seen later 1 41 false false ∧
    Seen later 2 40 false false ∧ Seen later 3 36 true true := by
  have l : Flare.Focus.Path.live program (tape later) 4 := active later rfl
  exact ⟨observe (fun j h => l j (by omega)) (addresses _).1 [false] rfl (by decide +kernel),
    observe (fun j h => l j (by omega)) (addresses _).2.1 [false,true] rfl (by decide +kernel),
    observe (fun j h => l j (by omega)) (addresses _).2.2 [true] rfl (by decide +kernel),
    finalTap later rfl⟩

theorem falseHigh :
    Seen .one 1 41 false true ∧
    ¬Binary.Mark (sender .one) [2,0] 1 ((sender .one).row (atAge .one 1)) := by
  have l : Flare.Focus.Path.live program (tape .one) 2 := fun j _ => (continued j).1
  refine ⟨observe l (addresses _).2.1 [true] rfl (by decide +kernel),?_⟩
  exact mt (Binary.marked (sender .one) (p:=target)
    (advancing .one 1 l).1).mpr (continued 1).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
