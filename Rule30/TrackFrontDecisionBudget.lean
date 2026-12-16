import Rule30.TrackFrontDecisionRank

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

/-! The rank proves strict progress of a single integer on every
step which has not yet reached a contact. -/

def level (x : Row) (q a : Int) :=
  100*(a+mark x q a) - ↑(measure x q a)

def Reached (x : Row) (q : Int) (n : Nat) :=
  ∃t : Nat,t≤n ∧ ∃b,Spot (run x t) (q+39*↑t) b ∧ Terminal (run x t) (q+39*↑t) b

variable {x : Row} {q a b : Int} {n : Nat}

theorem advances (h : Spot x q a) (g : Spot (step x) (q+39) b)
    (f : ¬Terminal x q a) (u : ¬Terminal (step x) (q+39) b) :
    level x q a+1≤level (step x) (q+39) b := by
  have m := (once h g).1 (Int.lt_of_not_ge fun e => u (.inl e))
  have w := ceiling (step x) (q+39) b
  unfold level
  by_cases d : a+mark x q a=b+mark (step x) (q+39) b
  · have := lower h g f d
    omega
  omega

theorem overTime (h : Spot x q a) (n : Nat) (r : ¬Reached x q n) :
    ∃b,Spot (run x n) (q+39*↑n) b ∧
       level x q a+↑n≤level (run x n) (q+39*↑n) b := by
  induction n with
  | zero =>
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero,Int.add_zero]
    exact ⟨a,h,by omega⟩
  | succ n ih =>
    have u : ¬Reached x q n := by
      rintro ⟨t,l,y⟩
      exact r ⟨t,by omega,y⟩
    obtain ⟨b,g,z⟩ := ih u
    obtain ⟨c,v⟩ := g.next
    have f : ¬Terminal (run x n) (q+39*↑n) b := fun s => u ⟨n,by omega,b,g,s⟩
    have e : ¬Terminal (step (run x n)) (q+39*↑n+39) c := by
      intro s
      apply r
      refine ⟨n+1,by omega,c,?_⟩
      rw [run,show q+39*↑(n+1:Nat)=q+39*↑n+39 by omega]
      exact ⟨v,s⟩
    have y := advances g v f e
    rw [run,show q+39*↑(n+1:Nat)=q+39*↑n+39 by omega]
    exact ⟨c,v,by omega⟩

theorem budget (h : Spot x q a) (g : Spot (run x 17800) (q+39*17800) b)
    (u : b≤a+164) : Reached x q 17800 := by
  apply Classical.byContradiction
  intro r
  obtain ⟨c,v,w⟩ := overTime h 17800 r
  have e : c=b := unique v g
  have m := range h
  have l := range v
  have f : mark (run x 17800) (q+39*↑(17800:Nat)) c<16 :=
    Int.lt_of_not_ge fun i => r ⟨17800,by omega,c,v,.inl i⟩
  have k := ceiling x q a
  unfold level at w
  omega

end Rule30.TrackFront.Decision
