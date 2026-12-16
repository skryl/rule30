import Rule30.TrackFrontArrival

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

open QueueVeto.FuseLine (First live)
open QueueVeto.FuseTrack.Phase (heard)

variable {x : Row} {q a b i : Int} {T : Nat}

theorem timed (h : Spot x q a) (s : i+14≤a) (e : (q+i)%13=1)
    (g : Spot (run x T) (q+39*↑T) b) (u : 16≤mark (run x T) (q+39*↑T) b)
    (d : i+15≤b) :
    ∃t : Nat,↑t=↑T+2*(b-i)+30-mark (run x T) (q+39*↑T) b ∧
      First x i t ∧ live (run x t) i := by
  obtain ⟨v,l,c,z,y,f,r⟩ := regenerate g u
  rw [←run_add] at y
  obtain ⟨t,m,j,k⟩ := arrival h e s y (by omega) (by omega)
  exact ⟨t,by omega,j,k⟩

theorem early (h : Spot x q a) (g : Spot (run x T) (q+39*↑T) b)
    (u : 16≤mark (run x T) (q+39*↑T) b) :
    ∃t : Nat,t≤T ∧ ∃c,a-14≤c ∧ Spot (run x t) (q+39*↑t) c ∧
      16≤mark (run x t) (q+39*↑t) c := by
  induction T generalizing b with
  | zero =>
    have k := g
    rw [run,Int.natCast_zero,Int.mul_zero,Int.add_zero] at k
    have := unique h k
    exact ⟨0,by omega,b,by omega,g,u⟩
  | succ T ih =>
    obtain ⟨c,k,r⟩ := walk h T
    by_cases w : 16≤mark (run x T) (q+39*↑T) c
    · obtain ⟨t,l,d,v⟩ := ih k w
      exact ⟨t,by omega,d,v⟩
    have p := r.1 (by omega)
    have l := range h
    have m := range k
    have f := g
    unfold Spot at f
    rw [run,show q+39*↑(T+1:Nat)+b=q+39*↑T+c+39+(b-c) by omega] at f
    have := Edge.lower k f
    exact ⟨T+1,by omega,b,by omega,g,u⟩

theorem alarm (h : Spot x q a) (e : (q+i)%13=1) (s : i+29≤a) :
    heard x i ↔ Fired x q := by
  constructor
  · rintro ⟨t,p⟩
    exact Classical.byContradiction fun n =>
      absent e (fun j _ => waiting h (by omega) n j) p
  rintro ⟨T,b,g,u⟩
  obtain ⟨j,_,c,d,v,w⟩ := early h g u
  obtain ⟨t,_,f,_⟩ := timed h (by omega) e v w (by omega)
  exact ⟨t,f.1⟩

end Rule30.TrackFront
