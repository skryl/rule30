import Rule30.LampStopMeterLiveCharge

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 15000

/-!
A small prefix of the alternative body emits a new pulse train.
The rest is the original passive word, preserving the stored bit.
-/

namespace Field.Machine.Finite.Beacon.Charge
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x s : Tape} {n i k l o p : Nat} {u v : Trace} {c b : Bool} {w : List Bool}

private theorem projected (f : Works u (register c) w k) (hn : 2≤n)
    (h : Future x n ((stack i).reverse++u)) (d : drop x n=prefixTape w s) :
    Running x (n+width w) (i+k) c := by
  obtain ⟨g,q⟩ := Live.split h
  rw [At,stack,train_size] at g
  rw [stack,train_size] at q
  have t : drop (steps x (12*i)) n=prefixTape w (fillTrace (stack i) s) := by
    rw [Repeat.before,g,d]
    exact shiftStock _ _ _
  obtain ⟨a,y⟩ := packet f hn ⟨q⟩ t
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from a,across g t,Nat.add_comm i k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

private theorem suffix (x : Tape) (n : Nat) (e : o+width w=124)
    (a : ∀j : Fin (width w),(other c).testBit (o+j)=prefixTape w empty j) :
    drop (shadow x n c) (n+o)=prefixTape w (drop x (n+124)) := by
  funext j
  by_cases l : j<width w
  · rw [early _ _ empty _ l,drop,Nat.add_assoc,(alternate x n c).1 _ (by omega)]
    exact a ⟨j,l⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : width w≤j)
  rw [late,←(alternate x n c).2,drop,drop,←Nat.add_assoc,Nat.add_assoc n o,e]

private theorem before (x : Tape) (n : Nat) (e : o+(l+2)≤124)
    (a : ∀j : Fin (l+2),(other c).testBit (o+j)=p.testBit j) :
    Window (shadow x n c) (n+o) (l+2) p.testBit := by
  intro j hj
  rw [Nat.add_assoc,(alternate x n c).1 _ (by omega)]
  exact a ⟨j,hj⟩

private theorem inspect (hn : 2≤n) (h : Future x n u)
    (g : Window x n (l+2) p.testBit) (a : 4≤u.length)
    (e : examine l p [] u v=true) : Future x (n+(l+2)) v := by
  rw [past_irrelevant a _ _ _ (trace x n 4)] at e
  exact examine_ok hn g rfl h e

open Link in
private theorem low (hn : 2≤n) (h : Future (shadow x n false) n (live b false)) :
    Running (shadow x n false) (n+124) 6 false := by
  let a := other false%2^28
  have e : examine 26 a [] (live b false) ((stack 1).reverse++register false)=true := by
    unfold a
    cases b <;> decide +kernel
  have r := inspect hn h (before (o:=0) x n (by decide) (by unfold a; decide +kernel))
    (by cases b <;> decide) e
  have t : Works (register false) (digits "200202000") [true] 1 := single (by decide +kernel)
  have f : Works (register false) (register false) (parse "110000") 5 :=
    t.follow (e47.follow (e11.follow (e37.follow (e4.follow e26))))
  exact projected f (by omega) r
    (suffix (o:=28) x n (by decide) (by decide +kernel))

open Link in
private theorem high (hn : 2≤n) (h : Future (shadow x n true) n (live true true)) :
    Running (shadow x n true) (n+124) 6 true := by
  let a := other true%2^48
  have e : examine 46 a [] (live true true) ((stack 2).reverse++register true)=true := by
    unfold a
    decide +kernel
  have r := inspect hn h (before (o:=0) x n (by decide) (by unfold a; decide +kernel)) (by decide) e
  have f : Works (register true) (register true) (parse "10000") 4 :=
    e94.follow (e26.follow (e16.follow (e37.follow e4)))
  exact projected f (by omega) r
    (suffix (o:=48) x n (by decide) (by decide +kernel))

private def bridge := digits "12121220122020021220122020202020"

open Link in
private theorem extra (hn : 2≤n) (h : Future (shadow x n true) n (live false true)) :
    Running (shadow x n true) (n+124) 7 true := by
  have e : examine 26 0x533da08 [] (live false true) bridge=true := by decide +kernel
  have a : examine 38 0xf8ba8f8ba0 [] bridge
      ((stack 4).reverse++digits "2002122001")=true := by decide +kernel
  have r := inspect hn h (before (o:=0) x n (by decide) (by decide +kernel)) (by decide) e
  have t := inspect (by omega) r
    (before (o:=28) x n (by decide) (by decide +kernel)) (by decide) a
  have f : Works (digits "2002122001") (register true) (parse "0000") 3 :=
    e30.follow (e10.follow (e35.follow e2))
  exact projected f (by omega) t
    (suffix (o:=68) x n (by decide) (by decide +kernel))

theorem altered (hn : 2≤n) (h : Mark x n (live b c)) :
    Running (shadow x n c) (n+124) (6+(c && !b).toNat) c := by
  have u := Race.Guard.agree hn h.future (east x n c)
  cases c
  · exact low hn u
  cases b
  · exact extra hn u
  exact high hn u

end Field.Machine.Finite.Beacon.Charge
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
