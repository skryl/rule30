import Rule30.TrackFrontRestartHigh

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

variable {x : Row} {a : Int}

def Found (x : Row) (a : Int) (n : Nat) :=
  ∃ k : Nat,k≤n ∧ Ready (run x (11*k)) a ∧
    (Low x a k ∨ word (run x (11*k)) a 4=10)

theorem later {m n : Nat} (g : Found (run x 11) a n) (l : n<m) :
    Found x a m := by
  obtain ⟨k,v,y⟩ := g
  refine ⟨k+1,by omega,?_⟩
  unfold Low at y ⊢
  rw [show 11*(k+1)=11+11*k by omega,run_add]
  exact y

theorem soon (good : check 32 6 62 0=true) (n : Nat) (g : Ready x a)
    (b : word x a 6=62 → score x a≤n) : Found x a (n+1) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases f : x (a+3)=false
    · exact ⟨0,by omega,g,.inl f⟩
    have l : x (a+3)=true := by simpa using f
    have u := Coupler.Wicket.rearm g l
    rcases casesHigh g l with p|p|p
    · exact ⟨0,by omega,g,.inr p⟩
    · exact ⟨1,by omega,u,.inr (fresh g.1 p)⟩
    have w := b p
    obtain ⟨_,_,_,e,_⟩ := start good x a p
    apply later (n:=n-1+1) _ (by omega)
    apply ih (n-1) (by omega) u
    intro z
    have d := drops good g.1 (fun s => f (g.2.1.mp s)) p z
    omega

end Rule30.TrackFront.Restart
