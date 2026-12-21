import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseWaveEmit

/-!
A single control bit at the first handoff. Changing that bit
changes the transmitted phase, even with the same upstream trits.
Thereafter one small marker and the same band repeat indefinitely.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Wave

structure Active (x : Tape) (n : Nat) (b d : Bool) : Prop where
  source : Future x n (rest b)
  data : Window x n 41 (cmd d).testBit
  west : drop x (n+41)=fill hot (drop band 41)

structure Rolling (x : Tape) (n : Nat) (b : Bool) : Prop where
  payload : Future x n (mark b)
  west : drop x n=band

private theorem front : ∀b,∀j : Fin 41,
    fill (if b then warm else cold) band j.val=(cmd b).testBit j.val := by
  decide +kernel

theorem hand (h : Future x n (gap b)) (d : drop x n=band) :
    Active (push x) n b b := by
  rw [show gap b=(if b then warm else cold)::rest b by cases b <;> rfl,future_cons] at h
  refine ⟨h.2,?_,?_⟩
  · have p : drop (push x) n=fill (state (push x) n) (drop x n) := Repeat.before _ _ 1
    intro j l
    change drop (push x) n j=_
    rw [p,h.1,d]
    exact front _ ⟨j,l⟩
  have p : drop (push x) (n+41)=fill (state (push x) (n+41)) (drop x (n+41)) :=
    Repeat.before _ _ 1
  have g : state (push x) (n+41)=hot := by
    rw [show n+41=n+39+2 by omega,Growth.decode,
        show x (n+39)=band 39 from congrFun d 39,
        show x (n+39+1)=band 40 from congrFun d 40]
    rfl
  rw [p,g,Rec.split,d]

theorem Active.control (h : Active x n b d) : x n=d := by
  have e := h.data 0 (by decide)
  exact e.trans (by cases d <;> rfl)

theorem Active.edit (h : Active x n b d) (hn : 10≤n) (u : Bool) :
    Active (alter x (n-10) u) n b u := by
  constructor
  · apply Race.Guard.agree (by omega) h.source
    intro j l
    rw [alter,if_neg (by omega)]
  · have f : ∀d u,∀j : Fin 41,0<j.val →
        (cmd d).testBit j.val=(cmd u).testBit j.val := by decide +kernel
    intro j l
    by_cases q : j=0
    · subst j
      rw [alter,if_pos (by omega)]
      cases u <;> rfl
    rw [alter,if_neg (by omega),h.data _ l]
    exact f d u ⟨j,l⟩ (by change 0<j;omega)
  funext j
  rw [←h.west,drop,drop,alter,if_neg (by omega)]

theorem Active.send (hn : 2≤n) (h : Active x n b d) :
    Rolling (steps x 26) (n+41) d := by
  have p := first b d hn h.source h.data
  rw [←List.reverse_reverse later] at p
  obtain ⟨q,r⟩ := Live.split p
  rw [At,show later.reverse.length=26 by rfl] at q
  rw [show later.reverse.length=26 by rfl] at r
  refine ⟨r,?_⟩
  rw [Repeat.before,q,h.west]
  have e := next
  rw [show lead=hot::later by rfl,List.reverse_cons,fill_append] at e
  exact e

theorem Rolling.step (hn : 2≤n) (h : Rolling x n b) :
    Rolling (steps x 27) (n+41) b := by
  have w : Window x n 41 readWord.testBit := by
    intro j l
    change drop x n j=_
    rw [h.west,band,tiles,Nat.mod_eq_of_lt (by omega)]
  have p := following b hn h.payload w
  rw [←List.reverse_reverse lead] at p
  obtain ⟨q,r⟩ := Live.split p
  rw [At,show lead.reverse.length=27 by rfl] at q
  rw [show lead.reverse.length=27 by rfl] at r
  refine ⟨r,?_⟩
  rw [Repeat.before,q,Rec.split,h.west,next]

theorem Rolling.many (hn : 2≤n) (h : Rolling x n b) (j : Nat) :
    Rolling (steps x (27*j)) (n+41*j) b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc n]
    exact ih.step (by omega)

theorem Rolling.read (h : Rolling x (n+1) b) :
    x n=(!b) ∧ push x n=b := by
  have p : Mark x (n+1) (mark b) := ⟨h.payload⟩
  cases b
  · exact ⟨Field.extract (q:=hot) p 0 rfl,Field.extract (q:=warm) p 1 rfl⟩
  exact ⟨Field.extract (q:=warm) p 0 rfl,Field.extract (q:=hot) p 1 rfl⟩

end Wave
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
