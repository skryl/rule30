import Rule30.CouplerAfterimageSource

/-! The copies include the actual physical edge trigger, the
first anomaly test, and all later confirmations on that column.
Only an initial period of blank readings has been added. -/
namespace Rule30.Coupler.Afterimage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Chorus (Local Admits Count Recorded)
open QueueVeto.FuseLine (pulse)
variable {x y : Row} {d t : Nat} {s z : Int}

theorem Match.wake (h : Match x y d z) (f : Wake y z t) :
    Wake x (z-39*↑d) (d+t) := by
  refine ⟨(h.2 t).trans f.1,?_⟩
  intro u e
  by_cases l : u<d
  · exact h.1 _ l
  rw [←Nat.add_sub_of_le (by omega : d≤u),h.2]
  exact f.2 _ (by omega)

theorem pulseAt (g : ∀i,run x i s=run y i z) (t : Nat) :
    pulse x s t ↔ pulse y z t := by
  rw [pulse,pulse,g,g,g]

theorem hearAt (g : ∀i,run x i s=run y i z) :
    Hear x s ↔ Hear y z := by
  simp only [Current.Hear,Current.drift,g,pulseAt g]

theorem Match.hear (h : Match x y d s) (t : Nat) :
    Hear (run x (d+t)) (s-39*↑d) ↔ Hear (run y t) s := by
  apply hearAt
  intro i
  rw [←run_add,←run_add,Nat.add_assoc,h.2]

theorem Match.tone (h : Match x y d s) (p : pulse y s t) :
    pulse x (s-39*↑d) (d+t) := by
  apply Chorus.raised
  exact (pulseAt (x:=run x d) (s:=s-39*↑d) (y:=y) (z:=s)
    (fun i => by rw [←run_add,h.2]) t).mpr p

theorem Match.actual {K : Nat} (h : Match x y d s) (w : Match x y d z)
    (g : Recorded y z s K) : Recorded x (z-39*↑d) (s-39*↑d) K := by
  obtain ⟨u,a,b,f,l,q⟩ := g
  refine ⟨_,w.wake a,(h.hear u).mpr b,fun i => d+f i,
    fun i => Nat.add_lt_add_left (l i) _,?_⟩
  intro i e
  exact ⟨Nat.add_lt_add_left (q _ e).1 _,h.tone (q _ e).2⟩

theorem Match.one {K δ : Nat} (h : Match x y d s) (g : Count y s δ K) :
    Count x (s-39*↑d) δ K := by
  obtain ⟨u,a,b,f,l,q⟩ := g
  refine ⟨_,h.wake a,?_,fun i => d+f i,fun i => Nat.add_lt_add_left (l i) _,?_⟩
  · rw [Nat.add_assoc]
    exact (h.hear _).mpr b
  intro i e
  rw [Nat.add_assoc]
  exact ⟨Nat.add_lt_add_left (q _ e).1 _,h.tone (q _ e).2⟩

end Rule30.Coupler.Afterimage
