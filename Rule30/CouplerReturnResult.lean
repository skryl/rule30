import Rule30.CouplerReturnSignal

/-! Exact local release, perpetual protection and the ordinary
moving simulation on every later recurrent write. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)
open Queue.Flare
open Corridor (Clear)
open Corridor.Terminal (socket pin)

open Column.Heartbeat (intact breaks)
open Queue.Flare.Focus.Path (elapsed)
def position (P : Word) (q h : Nat) (w : Word) (t : Nat) :=
  Corridor.Terminal.ray (depth P q h w)+↑t
def sample (P : Word) (q h : Nat) (w : Word) :=
  (plateAt P).P*(Focus.Path.elapsed (prog P) (Weave.input w) (index q h)+Queue.skip (3*index q h) false)

theorem projection (P : Word) (x : w.length=length q h) (i : Nat)
    (t : live (prog P) (Weave.input w) i) :
    let y : Row := fun j => run (row P q h w) (moment P w i) (center P q h w+j+↑(moment P w i))
    (mount P x).clock.State (state (prog P) (Weave.input w) i) y ∧
    ((∃ z,(mount P x).clock.Move (prog P).size (Queue.data (prog P)).length y z) ↔
      atStep P w i≠[]) := by
  dsimp only
  have z : (mount P x).clock.State (state (prog P) (Weave.input w) i) (fun j =>
      run (row P q h w) (moment P w i) (center P q h w+j+↑(moment P w i))) :=
    ⟨3*i,(Focus.Path.reaches t).1,funext (physical P x i t)⟩
  exact ⟨z,((mount P x).clock.transition (mount P x).enabled z).1⟩

theorem recurring (g : Shape P q) (x : Reads w q h true) (n : Nat) :
    let i := stage P w h n
    let spot := center P q h w
    let y : Row := fun j => run (row P q h w) (moment P w i) (spot+j+↑(moment P w i))
    (mount P x.1).clock.State (state (prog P) (Weave.input w) i) y ∧
    ∃ v,atStep P w i=true::v ∧ atStep P w (i+1)=v++out P true := by
  obtain ⟨l,v,hv,_,s⟩ := generated g x n
  exact ⟨(projection P x.1 _ (fun _ t => l _ (Nat.lt_succ_of_lt t))).1,_,hv,s⟩

theorem lit (g : Shape P q) (x : Aligned P q h w b) :
    run (row P q h w) (sample P q h w) (position P q h w (sample P q h w))=b ∧
    sample P q h w<Corridor.length (depth P q h w) := by
  obtain ⟨l,u,e,_,_⟩ := selected g x.1
  have t : live (prog P) (Weave.input w) (index q h) := fun _ a => l _ (Nat.lt_succ_of_lt a)
  have m : age w+Focus.Path.elapsed (prog P) (Weave.input w) (index q h)=
      launch (3*index q h) (atStep P w (index q h)) := (Focus.Path.reaches t).2
  constructor
  · rw [position,show Corridor.Terminal.ray (depth P q h w)=
       center P q h w+(plateAt P).tap (rank q h) by unfold center;omega,
       sample,retained P x.1.1 _ _ (Int.le_refl _),←Nat.add_assoc,m,rank,
       Bool.eq_iff_iff,Queue.Lamp.head,e]
    simp
  obtain ⟨n,p,z⟩ := later g x
  rw [Corridor.Terminal.echoAt,←m] at z
  have y := Nat.mul_pos (Nat.two_pow_pos (3*index q h+2)) p
  rw [sample,(fits P x.1.1).2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) ((panel (prog P)).e.positive _)

theorem alarm (g : Shape P q) (x : Aligned P q h w false) :
    breaks (row P q h w) (605*depth P q h w+171) ∧
    Column.initialPair (row P q h w) (605*depth P q h w+170) := by
  obtain ⟨_,_,e⟩ := landing g x
  obtain ⟨_,v,t,_,_⟩ := selected g x.1
  have f : breaks (row P q h w) (605*depth P q h w+171) :=
    e.first (by unfold index;omega) (fits P x.1.1).1 (by rw [t];simp)
  exact ⟨f,(Column.Heartbeat.pair_time (corridor P x.1.1).start.ready.armed).mp f⟩

theorem quiet (g : Shape P q) (x : Aligned P q h w true) :
    intact (row P q h w) := by
  obtain ⟨_,_,e⟩ := landing g x
  obtain ⟨_,v,t,_,_⟩ := selected g x.1
  exact e.silent (by unfold index;omega) (fits P x.1.1).1 (by rw [t];rfl)

theorem veto (g : Shape P q) (x : Aligned P q h w b) :
    rings (Copy.flip (run (row P q h w) (Corridor.length (depth P q h w))) (pin (depth P q h w))) ↔
    ¬Stops (machine P).compile (false,w) := by
  obtain ⟨_,_,e⟩ := landing g x
  rw [←detected g x,encoded P x.1.1,Column.equivalence (corridor P x.1.1).start.ready.armed]
  exact e.diagnostic (by unfold index;omega) (fits P x.1.1).1

end Rule30.Coupler.Return
