import Rule30.CopperGuardDropNoise

/-!
A live Siren execution with repeated fastest-path losses, then a
later contact and a fixed stationary report. The terminal packet
uses the slower Canal chain, with an opportunity selected by n.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Watched (alarm)

def Earlier (n j : Nat) :=
  let i := GuardRetry.slot j
  reads n false i (Siren.flag++Siren.render (Siren.train j)) ∧
  [gauge n i,gauge n (i+1),gauge n (i+2),gauge n (i+3)]=Siren.flag ∧
  ∃ s<T n,
    Window n i s ∧ physicalBit n i s=false ∧
    Rightmost (run (changed n i (tick n false i)) (s-tick n false i))
      (row n s) (emitter n i s) ∧
    Arrives (row n s) (changed n i s) (emitter n i s) 1 ∧
    Lost n i s ∧
    edge n≤emitter n i s ∧
    (∀ y, WestEqual (row n s) y (emitter n i s) → Whole n s y) ∧
    (∀ t, s+t≤123*T n → ¬alarm.fires (run (changed n i s) t))

theorem dropped (n j : Nat) (h : j<skips n) : Earlier n j := by
  have l : GuardRetry.slot j+1<count n := by unfold GuardRetry.slot GuardRetry.count;omega
  have v : GuardRetry.slot j≤count n := by omega
  have m := GuardRetry.missed n j h
  have e : (current false (GuardRetry.slot j)).tape=
      false::true::true::false::Siren.render (Siren.train j) := (copied j).1
  obtain ⟨s,g⟩ := available n (GuardRetry.slot j) v _ e
  have k := GuardRetry.earlier n false l
  rw [GuardRetry.time] at k
  have p : s<T n := by have := g.2.1;unfold T;omega
  have r := Nat.le_of_lt p
  exact ⟨m.1,m.2.2.2.1,s,p,g,genuine _ _ v _ g.1 _ _ e,retained g,transferred g.2.2.2,
    loss v r g.2.2.2,(window _ _ _ v r).1,fun _ z => same v r z,dark (same v r (west n (GuardRetry.slot j) s))⟩

theorem recovered (n : Nat) :
    (∀ j<2+2*n, Earlier n j) ∧
    (reads n false (count n) (Siren.flag++GuardRetry.payload n) ∧
      line n (count n)=(socket n).origin ∧
      tick n false (count n)=T n ∧
      run (initialRow n false) (T n) (socket n).origin=false) ∧
    Watched.Control.First (initialRow n false) (130*T n+201) ∧
    (∀ t, ¬alarm.fires (run (initialRow n true) t)) ∧
    (∀ t, ¬alarm.fires (GuardRetry.edited n false t)) := by
  have e : (socket n).due=130*T n+201 := by rw [Socket.due,links,T];omega
  exact ⟨dropped n,⟨(GuardRetry.arrival n).1,(GuardRetry.arrival n).2.1,
    GuardRetry.time n,GuardRetry.capture n false⟩,e ▸ GuardRetry.report n,
    GuardRetry.never n,GuardRetry.veto n⟩

end Rule30.Copper.GuardDrop
