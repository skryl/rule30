import Rule30.BobbinSeamReject

/-! The descendants share one ordinary orbit and one fixed detector. Dates are observer supplied. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


structure Network (i : Nat) : Prop where
  parent : High (A.input u) i 4
  rounds : ∀ n, Round (A.input u) (spine (A.input u) i n) (spine (A.input u) i (n+1))
  sprout : ∀ n, Child (A.input u) (spine (A.input u) i n) 2 (branch (A.input u) i n 0)
  copies : ∀ n k, Child (A.input u) (branch (A.input u) i n k) 2 (branch (A.input u) i n (k+1))
  edges : ∀ j k t,Child (A.input u) j k t → Generated A u j k t true ∧ Pulse A u j (t+1)
  delay : ∀ n j k t,spine (A.input u) i n≤j → Child (A.input u) j k t →
    j+(read (A.input u) i).ones.length+n≤t
  present : ∀ m t,spine (A.input u) i m≤t → ∀ n,n<m →
    ∃ k,Pending (A.input u) t (branch (A.input u) i n k) ∧
      Wire A u t (branch (A.input u) i n k-t) true
  separate : ∀ n m k l t,Pending (A.input u) t (branch (A.input u) i n k) →
    Pending (A.input u) t (branch (A.input u) i m l) → n≠m →
    site A u t (branch (A.input u) i n k-t)≠site A u t (branch (A.input u) i m l-t)

theorem network (h : High (A.input u) i 4) : Network A u i := by
  refine ⟨h,roundAt h,fork h,self h,fun _ _ _ c => c.link _ _,
    fun n _ _ _ l c => waitBound h n l c,?_,fun _ _ _ _ _ c d v => independent _ _ h c d v⟩
  intro m t p n l
  obtain ⟨k,g⟩ := together h m p n l
  exact ⟨k,g,addressed _ _ g.2.2⟩

theorem ongoing (a : Bool) :
    Network test [a,a] (ancestor a) ∧
    (∀ t,¬Watched.alarm.fires (run ((Hinge.encoding test).row [a,a]) t)) ∧
    (∀ T L,∃ t v,T<Hinge.time test [a,a] t ∧ L<List.length v ∧
      Hinge.seen test [a,a] t v ∧
      ∀ n,n<L → ∃ k,Pending (test.input [a,a]) t (branch (test.input [a,a]) (ancestor a) n k)) := by
  have h := (seedHigh a).1
  have q : test.accept [a,a]=false := Bool.xor_self _
  rw [Hinge.installed]
  refine ⟨network _ _ h,Hinge.quiet _ _ q,?_⟩
  intro T L
  let t := spine (test.input [a,a]) (ancestor a) (T+L+1)
  have f := Hinge.forever _ _ q t
  have d := Hinge.elapsed _ _ f
  have m := march h (T+L+1)
  have b := size (test.input [a,a]) t
  refine ⟨t,_,?_,?_,Hinge.read _ _ f rfl,?_⟩
  · unfold t at *;omega
  · unfold t at *;omega
  exact fun n l => waiting h n (spineLt h (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
