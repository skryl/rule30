import Rule30.TrackForkOrder

/-! All generation boundaries through the variable-length append
and the following read. The program bit selects P=1 or P=11. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackKiln (source)
set_option Elab.async false

def date (d j : Nat) :=
  if j≤2*d+2 then clock j else stop d+20*(j-(2*d+2))

theorem middle (p : Bool) (v : Word) :
    Weave.middle (Weave.stream (Track.machine (program p)).compile (true,v))=v.flatMap (long p) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [Weave.middle,Weave.stream,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]
    cases p <;> cases a <;> rfl

variable {d m k : Nat} {w : Word}

theorem switching (p : Bool) (l : w.length=2^d*m) (o : m%2=1) :
    (Track.machine (program p)).state (false,w) (d+1)=(true,thin w (d+1)) := by
  obtain ⟨u,h,v,e⟩ := Track.down (program p) w _ _ l
  have t : u=thin w d := List.ext_getElem? (fun i => by rw [e,thin_at])
  rw [Weave.Machine.state,h,Track.halve,v,decide_eq_true o,t,next]

theorem switched (p : Bool) (l : w.length=2^d*m) (o : m%2=1) :
    Code.epoch (source (program p) w) (2*d+2)=
      Weave.start (Track.machine (program p)).compile (true,thin w (d+1)) := by
  rw [show 2*d+2=2*(d+1) by omega,canonical,Weave.at_round,
    Weave.Machine.simulated,switching p l o]

theorem rule_five (p : Bool) (l : w.length=2^d*m) (o : m%2=1)
    (i : Nat) (a : w[2^(d+1)*i]?=some true) :
    let t := Weave.clock (Track.machine (program p)).compile (false,w) (d+1)
    Track.Fires (source (program p) w) 5 (t+(8*i+1)) := by
  have c := Weave.Machine.reached (Track.machine (program p)) (false,w) (d+1)
  rw [switching p l o] at c
  exact (Track.Shape.first_fires (program p) true ((thin_at w (d+1) i).trans a)).shift c

theorem boundary (p : Bool) (l : w.length=2^d*m) (o : m%2=1) :
    let s := source (program p) w
    let f := scan (board p d w) d w.length
    f (stop d)=(Code.epoch s (2*d+2)).tape ∧
    f (stop d+20)=(Code.epoch s (2*d+3)).tape ∧
    f (stop d+40)=(Code.epoch s (2*d+4)).tape := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [switched p l o,stop,show 2*d+2=2*(d+1) by omega,first _ _ _ _ (by omega)]
    rfl
  · rw [third,Code.epoch,switched p l o,Weave.first]
    exact (middle _ _).symm
  rw [fourth,show 2*d+4=2*(d+1+1) by omega,canonical,Weave.at_round,
    Weave.Machine.simulated,Weave.Machine.state,switching p l o,Track.substitute]
  rfl

theorem generations (p : Bool) (l : w.length=2^d*m) (o : m%2=1) :
    let x := board p d w
    let s := source (program p) w
    TrackBrake.inlet x (d+1) w.length=s.tape ∧
    ∀ j,j≤2*d+4 → scan x d w.length (date d j)=(Code.epoch s j).tape := by
  dsimp only
  refine ⟨inlet _ _ _,?_⟩
  intro j h
  have b := boundary p l o
  rw [date]
  by_cases a : j=2*d+4
  · rw [a,if_neg (by omega),show 2*d+4-(2*d+2)=2 by omega]
    exact b.2.2
  by_cases c : j=2*d+3
  · rw [c,if_neg (by omega),show 2*d+3-(2*d+2)=1 by omega]
    exact b.2.1
  rw [if_pos (by omega)]
  by_cases e : j=2*d+2
  · rw [e];exact b.1
  obtain ⟨k,hk,r|r⟩ : ∃k,k≤d ∧ (j=2*k ∨ j=2*k+1) := ⟨j/2,by omega,by omega⟩
  · rw [r,first _ _ _ _ (by omega),reaches _ l hk];rfl
  rw [r,second _ _ _ _ hk,Code.epoch,reaches _ l hk,Weave.first]
  exact (TrackKiln.middle _ _).symm

end Rule30.TrackFork
