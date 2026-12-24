import Rule30.CouplerStripeSelectBankVoteEastRulerTrace

/-! One unedited orbit per eastern input. For every
width, one constant spacing gives all words repeatedly, with the
first difference selecting the actual following marker. Full
matches lead to an unbounded set of further addresses. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Machine (x : Row) (j n : Nat) (p : Point) (q : Nat → Point)
    : Prop extends Window x j n p q where
  answerCode : Counter (answers x j p q)
  waitCode : Counter (flags x j p q)
  each : ∀m,∃k r,Round x j n p q m k r
  returns : ∀k l,∃m r,l≤m ∧ Round x j n p q m k r
  full : ∀v l,∃m k r,l≤m ∧ v<r.slot ∧ Round x j n p q m k r ∧
    Index.Match (answers x j p q m) (reference (answers x j p q)) n ∧
    Index.Match (flags x j p q m) (reference (flags x j p q)) n

variable {x : Row} {j n : Nat} {p : Point} {q : Nat → Point}

theorem farther (a : Levels x p q) (h : Seed x j) (i : Nat) :
    Bridge.marker (q i)< -14-↑i := by
  have g : Visit x p.tick p.slot p.side := a.start
  have b := multiple g.tick 2 (by decide)
  rw [Nat.mul_two] at b
  have u : Visit x (q i).tick (q i).slot (q i).side := a.visits _
  rw [a.times] at u
  exact East.depth h b u

theorem machine (a : Window x j n p q) (h : Seed x j) :
    Machine x j n p q := by
  obtain ⟨b,c⟩ := a.toLevels.digits h
  refine ⟨a,b,c,?_,?_,?_⟩
  · intro m
    obtain ⟨k,r,z⟩ := a.toLevels.round h m
    exact ⟨k,r,complete a h z⟩
  · intro k l
    obtain ⟨m,r,e,z⟩ := a.toLevels.again h k l
    exact ⟨m,r,e,complete a h z⟩
  intro v l
  obtain ⟨m,r,e,z⟩ := a.toLevels.again h (n+2*v) l
  have := farther a.toLevels h (n+2*v)
  have := Bridge.atMarker (q (n+2*v))
  exact ⟨m,n+2*v,r,e,by rw [z.slot];omega,complete a h z,z.word.test.mpr (by omega),
    z.timing.test.mpr (by omega)⟩

theorem allWidths (a : Levels x p q) (h : Seed x j) (n : Nat) :
    ∃d : Nat,Machine x j n (send p d) (fun i => send (q i) d) := by
  obtain ⟨d,f⟩ := widen a h n
  exact ⟨d,machine f h⟩

theorem binary (w : List Bool) (l : Nat) :
    ∃p q,l<p.slot ∧ Levels (encode w) p q ∧ ∀n : Nat,∃d : Nat,
      Machine (encode w) (w.length+32) n (send p d) (fun i => send (q i) d) := by
  have h := East.word w
  obtain ⟨s,_,c⟩ := bounded h
  obtain ⟨p,q,v,a⟩ := source h c.clock l
  exact ⟨p,q,v,a,allWidths a h⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
