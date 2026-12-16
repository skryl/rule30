import Rule30.TrackRayResult

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

structure Board where
  x : Row
  origin : Int
  initial : Nat → Prop

def place (u : Word) : Board :=
  ⟨encode u,-anchor u,fun d => ∃i,i≤base u ∧ d=depth i⟩

def bit (B : Board) (t d : Nat) := TrackRay.view (run B.x t) (B.origin+t) d

def EndAt (B : Board) (t d : Nat) := First (fun i => bit B t i=false) 0 d

def Known (B : Board) (t d : Nat) :=
  B.initial d ∨ ∃s,s<t ∧ EndAt B s d

def Fresh (B : Board) (t : Nat) := ∃d,EndAt B t d ∧ ¬Known B t d

theorem localLatch (B : Board) (t d : Nat) :
    Known B (t+1) d ↔ Known B t d ∨ EndAt B t d := by
  constructor
  · rintro (f|⟨s,l,v⟩)
    · exact .inl (.inl f)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|a
    · exact .inl (.inr ⟨s,a,v⟩)
    subst s;exact .inr v
  rintro ((g|⟨s,l,v⟩)|w)
  · exact .inl g
  · exact .inr ⟨s,by omega,v⟩
  exact .inr ⟨t,by omega,w⟩

variable (u : Word) (t : Nat)

theorem east : (place u).origin+↑t=tip u t := by unfold place tip;dsimp;omega

theorem terminal : EndAt (place u) t (TrackRay.length u t) := by
  rw [EndAt]
  unfold bit
  rw [east]
  exact TrackRay.denied u t

theorem exactEnd (d : Nat) :
    EndAt (place u) t d ↔ d=TrackRay.length u t :=
  ⟨fun e => First.unique e (terminal ..),by rintro rfl;exact terminal ..⟩

end Rule30.TrackStation
