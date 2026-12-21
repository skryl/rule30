import Rule30.GridRevisitMajorityTrailRotorGateExit

/-!
For either possible oldest bit with tail 10, setting one computed comparison cell changes both the next oldest bit and the counter. This diagnostic permits an arbitrary continuation.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio

namespace Gate
variable {h b : Bool}


def trial (x : Tape) (n : Nat) (b : Bool) := RingScan.replace (steps x 30) (n+15) b

theorem input (hn : 2≤n) (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=tape (feedback z) s) :
    Mark (trial x n b) (n+14) ((port14 h).drop 30) ∧
      drop (trial x n b) (n+62)=fillTrace past.reverse (tape (tail z) s) := by
  rw [decompose] at d
  obtain ⟨w,o⟩ := Stage.unpack d
  obtain ⟨e,r⟩ := Stage.unpack o
  have f := first hn a w
  have g := second (by omega) f e
  constructor
  · have l : Future x (n+14)
        (((port14 h).take 30).reverse.reverse ++ (port14 h).drop 30) := by
      simpa using f.future
    have y := (Live.split l).2
    rw [show ((port14 h).take 30).reverse.length=30 by cases h <;> decide +kernel] at y
    refine ⟨Race.Guard.agree (by omega) y ?_⟩
    intro j hj
    rw [trial,RingScan.replace,if_neg (by omega)]
  · have p : drop (trial x n b) (n+62)=drop (steps x 30) (n+62) := by
      funext j
      rw [drop,drop,trial,RingScan.replace,if_neg (by omega)]
    change drop x (n+62)=_ at r
    rw [p,Repeat.before,show trace (steps x 30) (n+62) 30=past.reverse from g.future,r]

theorem low (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=tape (feedback z) s) :
    Window (trial x n b) (n+14) 2 ((!h).toNat+2*b.toNat).testBit := by
  intro j hj
  have q : j=0 ∨ j=1 := by omega
  rcases q with rfl|rfl
  · rw [trial,RingScan.replace,if_neg (by omega),Nat.add_zero,front a d _ (by decide)]
    cases h <;> cases b <;> decide +kernel
  · rw [trial,RingScan.replace,if_pos (by omega)]
    cases h <;> cases b <;> decide

theorem high (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=tape (feedback z) s) :
    Window (trial x n b) (n+16) 46 (0x3a8f8a3e44de : Nat).testBit := by
  have p (j : Fin 46) :
      (Repeat.manyBits (early (h,true,false)) pilot).testBit (16+j.val)=
      (0x3a8f8a3e44de : Nat).testBit j.val := by
    cases h <;> decide +revert +kernel
  intro j hj
  rw [trial,RingScan.replace,if_neg (by omega),Nat.add_assoc,front a d _ (by omega)]
  exact p ⟨j,hj⟩

theorem debt (s : Tape) : fillTrace (stack 4) (reserve 28 s)=reserve 24 s := by
  have e : stack 28=stack 24 ++ stack 4 := by decide +kernel
  have a := Repeat.packed (stack 28) s
  rw [e,fill_append] at a
  have t := congrArg (Repeat.unscan (stack 24)) a
  rw [Repeat.unpacked,←e] at t
  exact t

theorem pass (hn : 2≤n) (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=send z s) :
    let y:=steps (trial x n b) 18
    Mark y (n+62) (port62 b) ∧ drop y (n+62)=tape (tail z) (reserve 24 s) := by
  rw [send] at d
  obtain ⟨m,t⟩ := input (b:=b) hn a d
  have y := opened (by omega) m (low a d)
  have f := changed (by omega) y (high a d)
  have p : Future (trial x n b) (n+62) (pending.reverse.reverse ++ port62 b) := by
    rw [List.reverse_reverse];exact f.future
  obtain ⟨w,u⟩ := Live.split p
  rw [At,show pending.reverse.length=18 by decide] at w
  rw [show pending.reverse.length=18 by decide] at u
  refine ⟨⟨u⟩,?_⟩
  dsimp only
  rw [Repeat.before,w,t,←fill_append,complete,(editedPanel b z).shift,debt]

theorem route (hn : 2≤n) (a : Mark x n (tripleCode (h,true,false)))
    (d : drop x n=send z s) (b : Bool) :
    Present (steps (trial x n b) 306) (n+500) b.toNat (delivered b z) ∧
      drop (steps (trial x n b) 306) (n+500)=s := by
  obtain ⟨p,w⟩ := pass (b:=b) hn a d
  have t := issue (by omega) p w
  rw [←steps_add] at t
  exact t

end Gate
end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
