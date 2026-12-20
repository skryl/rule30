import Rule30.BobbinRelayRailTwentyThreeParallelFieldRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A physical carry contact eighteen ticks before the next adder.
Exactly 42 rays remain of the fixed final field. At tick 426,
ray 621 holds the inverted new carry.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def beforePin := parse "0001010"
def last := parse "000"
def incoming (c : Bool) := if c then digits "200202" else digits "202121"
def word (c : Bool) : Nat := if c then 0x3c62f18bc67 else 0x3c62f18bc69
def bare : Nat := 0x3e28f8a3e28
def six := digits "212002"
def suffix (s : Tape) := fillTrace six s
def loaded (c : Bool) (s : Tape) := Rec.concat (word c).testBit 42 (suffix s)

variable {x s : Tape} {n : Nat} {c a b : Bool} {u v : Trace}

theorem truncate (h : Mark x n u) (e : ∃r, u=v++r) : Mark x n v := by
  obtain ⟨r,rfl⟩ := e
  have t := h.future
  have g := Live.split (x:=x) (n:=n) (u:=v.reverse) (a:=r)
    (by rw [List.reverse_reverse];exact t)
  refine ⟨?_⟩
  rw [Future,←List.length_reverse (as:=v)]
  exact g.1

private theorem arm0 :
    Works (total 0) (digits "202121") beforePin 6 :=
  Link.e4.follow (Link.e26.follow (Link.e16.follow (Link.e61.follow (Link.e33.follow (Link.e46.follow (Link.e10))))))

private theorem arm1 :
    Works (total 1) (digits "202121") beforePin 6 :=
  Link.e15.follow (Link.e35.follow (Link.e0.follow (Link.e54.follow (Link.e23.follow (Link.e46.follow (Link.e10))))))

private theorem arm2 :
    Works (total 2) (digits "20020202") beforePin 6 :=
  Link.e38.follow (Link.e1.follow (Link.e24.follow (Link.e49.follow (Link.e11.follow (Link.e62.follow (Link.e34))))))

private theorem arm3 :
    Works (total 3) (digits "20020201") beforePin 6 :=
  Link.e25.follow (Link.e14.follow (Link.e35.follow (Link.e42.follow (Link.e5.follow (Link.e55.follow (Link.e24))))))

theorem arm (hn : 2≤n) (h : Mark x n (total (c.toNat+a.toNat+b.toNat)))
    (d : drop x n=prefixTape beforePin s) (r : Stable s) :
    Mark (steps x 72) (n+110) (incoming (Parallel.carry c a b)) ∧
    drop (steps x 72) (n+110)=s := by
  have z : Works (total (c.toNat+a.toNat+b.toNat))
      (if c.toNat+a.toNat+b.toNat=3 then digits "20020201"
       else if c.toNat+a.toNat+b.toNat=2 then digits "20020202" else digits "202121")
      beforePin 6 := by
    cases c <;> cases a <;> cases b
    · exact arm0
    · exact arm1
    · exact arm1
    · exact arm2
    · exact arm1
    · exact arm2
    · exact arm2
    · exact arm3
  obtain ⟨m,g⟩ := (z hn h d r).1
  refine ⟨truncate m ?_,g⟩
  cases c <;> cases a <;> cases b
  · exact ⟨[],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[cold,hot],rfl⟩
  · exact ⟨[],rfl⟩
  · exact ⟨[cold,hot],rfl⟩
  · exact ⟨[cold,hot],rfl⟩
  · exact ⟨[cold,warm],rfl⟩

theorem finalTape (s : Tape) : prefixTape last s=Rec.concat bare.testBit 42 s := by
  have f (i : Fin 42) : prefixTape last empty i.val=bare.testBit i.val := by
    decide +revert +kernel
  funext i
  by_cases l : i<42
  · rw [Rec.concat,if_pos l,early last s empty i l]
    exact f ⟨i,l⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 42≤i)
  rw [Rec.concat,if_neg (by omega),show 42+r-42=r by omega]
  exact late last s r

theorem prepare (hn : 2≤n) (h : Mark x n (incoming c)) (d : drop x n=prefixTape last s) :
    drop (steps x 6) n=loaded c s := by
  rw [finalTape] at d
  obtain ⟨w,t⟩ := Stage.unpack d
  have a : trace (steps x 6) n 6=(incoming c).reverse := by
    have e := h.future
    rw [Future,show (incoming c).length=6 by cases c <;> rfl] at e
    exact e
  have b : trace (steps x 6) (n+42) 6=six := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2 r] at w ⊢
    have f := free_ok (Range.inside (l:=40) w)
      (by decide +kernel : free 40 (Range.pack bare 40) six.reverse=true)
    exact f
  have v : drop (steps x 6) (n+42)=suffix s := by rw [Repeat.before,b,t];rfl
  funext i
  by_cases l : i<42
  · rw [loaded,Rec.concat,if_pos l,Repeat.before,a]
    have e (c : Bool) (j : Fin 42) :
        (Repeat.manyBits (incoming c).reverse bare).testBit j.val=
          (word c).testBit j.val := by decide +revert +kernel
    have z := fillLocalMany (x:=drop x n) (y:=bare.testBit) w (incoming c).reverse i l
    rw [Repeat.many_ok] at z
    exact z.trans (e _ ⟨i,l⟩)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 42≤i)
  rw [loaded,Rec.concat,if_neg (by omega),show 42+r-42=r by omega,
    drop,←Nat.add_assoc]
  exact congrFun v r

theorem contact (hn : 2≤n) (h : Mark x n (register c))
    (d : drop x n=prefixTape (record a b) s) (z : Stable s) :
    drop (steps x 426) (n+618)=loaded (Parallel.carry c a b) s ∧
      steps x 426 (n+621)=(!Parallel.carry c a b) := by
  rw [record,pack,show restore=beforePin++last by rfl,pack beforePin last] at d
  obtain ⟨⟨m,f⟩,_⟩ := Works.follow (readFirst c a) (readSecond c a b)
    hn h d (prepend _ (prepend _ z))
  rw [count,(spans a b).1,(spans a b).2.1] at m f
  obtain ⟨g,p⟩ := arm (by omega) m f (prepend _ z)
  have u := prepare (by omega) g p
  rw [←steps_add,←steps_add] at u
  refine ⟨u,(congrFun u 3).trans ?_⟩
  cases Parallel.carry c a b <;> rfl

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
