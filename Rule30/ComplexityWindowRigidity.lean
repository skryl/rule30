import Rule30.ComplexityWindowStock
import Rule30.BobbinRelayRailProfileRelease

/-!
Allow any two counts, any output counts and an arbitrary incoming bit.
A response must return its continuation unchanged. This determines the
outgoing history even if no intermediate count has a specified response.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {w d j k r i m n : Nat} {x y : Tape} {a b : Bool}

def Responds (pack : Tape → Tape) (w d i : Nat) (a : Bool) (m : Nat) (b : Bool) :=
  ∀ {x s : Tape} {n : Nat}, 2≤n → Running x n i a → drop x n=pack s →
    Running (steps x d) (n+w) m b ∧ drop (steps x d) (n+w)=s

theorem commuteBack (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (t : Tape) (i : Nat) :
    reserve i (pack t)=pack (reserve i t) := by
  have z := transmitted stock later t
  funext q
  by_cases l : q<w
  · rw [unchanged z large i q l,stock.same _ (reserve i t) q l]
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  change drop (reserve i (pack t)) w p=drop (pack (reserve i t)) w p
  rw [stock.supply,reserve,Race.Guard.Stable.after,stock.supply,
      Lift.all (returns z large) i]
  change reserve i (reserve r t) p=reserve r (reserve i t) p
  rw [pool,pool,Nat.add_comm i r]

theorem commuteForward (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (t : Tape) (i : Nat) :
    fillTrace (stack i) (pack t)=pack (fillTrace (stack i) t) := by
  have e := commuteBack stock later large (fillTrace (stack i) t) i
  rw [reserve,reserve,Repeat.unpacked] at e
  rw [←e,Repeat.packed]

theorem trace_eq (hn : 2≤n) (e : ∀q<n,x q=y q) (d : Nat) :
    trace (steps x d) n d=trace (steps y d) n d := by
  let t := trace (steps x d) n d
  have h : Future x n t.reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    dsimp only [t]
    rw [Profile.size]
  have p := Race.Guard.agree hn h e
  rw [Future,List.length_reverse,List.reverse_reverse] at p
  dsimp only [t] at p
  rw [Profile.size] at p
  exact p.symm

theorem extendRun (u : Distance x n i) (v : Running (steps x (12*i)) n m b) :
    Running x n (i+m) b := by
  constructor
  · unfold Distance at u ⊢
    rw [Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from v.pulses,u,Nat.add_comm i m,append_train]
  · rw [Nat.mul_add,steps_add]
    exact v.mark

theorem concatenate (stock : Installed pack w r) {s t : Tape}
    (e : drop x n=pack s) :
    ∀q<n+w,x q=Rec.concat x n (pack t) q := by
  intro q l
  by_cases h : q<n
  · exact (if_pos h).symm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  change drop x n q=drop (Rec.concat x n (pack t)) n q
  rw [e,Rec.tail,stock.same _ t q (by omega)]

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
