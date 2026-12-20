import Rule30.BobbinRelayRailTwentyThreeParallelFieldOffset

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every ninth tick after a visit writes the first ray of a twenty-ray
record. The actual pin is high exactly on the last visit. This file
checks the two paths caused by complementing this one generated pin.
-/

namespace Field.Wake
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat}

def incoming (z : Bool) := firstTrace true z
def input (z : Bool) := (digits (if z then "200212200" else "200212201")).reverse
def following (z : Bool) := digits (if z then "020" else "220")
def prior := (digits "200212201").reverse
def remain (z : Bool) := (digits (if z then "220200212201220" else "220")).reverse
def mid (z : Bool) := digits (if z then "1220" else "2002122001220122")
def delay (z : Bool) : Nat := if z then 2 else 1
def pressed (z : Bool) : Nat := if z then 0x9ef3c else 0x9ef3d
def set (x : Tape) (n : Nat) (b : Bool) := RingScan.replace (steps x 9) n b

variable {z : Bool}

private theorem common (e : ∀j<n,x j=y j) : state x n=state y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,state,e n (by omega),ih (fun i h => e i (by omega))]

private theorem tap (h : Future x n (incoming z)) :
    trace (steps x 9) n 9=input z ∧ Future (steps x 9) n (following z) := by
  cases z
  · exact Live.split (x:=x) (n:=n) (u:=input false) (a:=following false) h
  · exact Live.split (x:=x) (n:=n) (u:=input true) (a:=following true) h

private theorem earlyTap (hn : 2≤n)
    (d : drop x n=prefixTape [true] s) :
    drop (steps x 9) (n+20)=fillTrace prior s := by
  change drop x n=Rec.concat (raw true).testBit 20 s at d
  obtain ⟨w,t⟩ := Stage.unpack d
  have f : trace (steps x 9) (n+20) 9=prior := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at w ⊢
    exact free_ok (Range.inside (l:=18) w)
      (by decide +kernel : free 18 (Range.pack (raw true) 18) prior.reverse=true)
  rw [Repeat.before,f,t]


private theorem window (h : Future x n (incoming z))
    (d : drop x n=prefixTape [true] s) :
    Window (set x n (!z)) n 20 (pressed z).testBit := by
  have w : ∀j<20,drop x n j=(raw true).testBit j := fun _ l => (congrFun d _).trans (if_pos l)
  have e (z : Bool) (i : Fin 20) :
      (if i.val=0 then !z else (Repeat.manyBits (input z) (raw true)).testBit i.val)=
        (pressed z).testBit i.val := by decide +revert +kernel
  intro i l
  simp only [set,RingScan.replace,show (n+i=n)=(i=0) by simp]
  change (if i=0 then !z else drop (steps x 9) n i)=_
  rw [Repeat.before,(tap h).1,fillLocalMany w _ i l,Repeat.many_ok]
  exact e z ⟨i,l⟩

private theorem cert (z : Bool) (u : Trace) :
    examine 18 (pressed z) ((if z then cold else warm)::u) (following z)
      ((remain z).reverse++mid z)=true := by
  have a (v : Bool) : examine 18 (pressed v) [if v then cold else warm] (following v)
      ((remain v).reverse++mid v)=true := by cases v <;> decide +kernel
  cases z
  · exact a false
  · exact a true

theorem trial (hn : 2≤n) (h : Future x n (incoming z)) (d : drop x n=prefixTape [true] s) :
    let y := steps (set x n (!z)) (12*delay z-9)
    Mark y (n+20) (mid z) ∧ drop y (n+20)=fillTrace (stack (delay z)) s := by
  have g : ∀j<n,steps x 9 j=set x n (!z) j := by
    intro j hj
    simp [set,RingScan.replace,show j≠n by omega]
  have a := tap h
  have e : state (set x n (!z)) n=if z then cold else warm := by
    rw [←common g]
    cases z
    · exact (List.cons.inj a.1).1
    · exact (List.cons.inj a.1).1
  have w := window h d
  have p : trace (set x n (!z)) n 4=(if z then cold else warm)::trace (scan (set x n (!z))) n 3 := by
    rw [trace,e]
  have y := examine_ok (l:=18) hn w p (Race.Guard.agree hn a.2 g) (cert z _)
  obtain ⟨b,j⟩ := Live.split y
  have t : drop (set x n (!z)) (n+20)=fillTrace prior s := by
    rw [←earlyTap hn d]
    funext i
    simp [drop,set,RingScan.replace,show n+20+i≠n by omega]
  have l : (remain z).length=12*delay z-9 := by cases z <;> rfl
  rw [At,l] at b
  rw [l] at j
  dsimp only
  refine ⟨⟨j⟩,?_⟩
  rw [Repeat.before,b,t,←fill_append]
  cases z <;> rfl

end Field.Wake

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
