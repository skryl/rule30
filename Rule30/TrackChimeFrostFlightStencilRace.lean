import Rule30.TrackChimeFrostFlightStencilPilot

/-! One-site moving trace. A transition before the geometric
pilot makes the empty decision. Otherwise the raw level up to
and including pilot contact gives the complement of the head. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {w u : Word} {b : Bool} {i n : Nat}

theorem ahead (i : Nat) : phase (trace i) (unitAt i)<crossing i := by
  rw [earliest,crossing]
  have := distanceBound i
  omega

theorem onTime (g : Online.At w i (b::u) n) :
    sense (seed w) i (n+crossing i)=true ∧
      ∀t,apart i n t → sense (seed w) i (n+t)=false := by
  rw [liveBurst g]
  refine ⟨(firstReference i).1,fun t u => ?_⟩
  exact (liveBurst g t).trans ((firstReference i).2 t ((geometry ..).mp u))

theorem leadTime (g : Online.At w i [] n) :
    let t := phase (trace i) (unitAt i)
    apart i n t ∧ sense (seed w) i (n+t)=true ∧
      ∀s,s<t → sense (seed w) i (n+s)=false := by
  have e : age w+n=unitAt i := by rw [g,Snap.beginTime,Snap.pack];simp
  have h := monitor w i (by omega)
  rw [show unitAt i-age w=n by omega] at h
  exact ⟨(geometry ..).mpr (ahead _),h⟩

theorem race (g : Online.At w i u n) : Early (seed w) i n ↔ u=[] := by
  cases u with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨_,(leadTime g).1,(leadTime g).2.1⟩⟩
  | cons b u =>
    constructor
    · rintro ⟨t,l,h⟩
      rw [(onTime g).2 _ l] at h;contradiction
    intro h;contradiction

theorem bit (g : Online.At w i (b::u) n) (t : Nat) (l : t≤crossing i) :
    run (seed w) (n+t) (receiver i (n+t))=(!b) := by
  have z : trace i t=false := by
    rw [trace,Ruler.frame]
    have h : offset i=15-↑(singleton.distance (3*i+1)) := rfl
    unfold crossing at l
    have v := positive (3*i+1)
    exact (edgeSpark.after t).2 _ (by omega)
  change Ruler.frame (seed w) (n+t) (offset i)=_
  rw [liveSample g,z,Bool.false_xor]

theorem transition (x : Row) (i n : Nat) :
    Early x i n ↔ ∃t,apart i n t ∧
      run x (n+t) (receiver i (n+t))≠run x (n+t+1) (receiver i (n+t)+1) := by
  unfold Early
  apply exists_congr
  intro t
  rw [stepSense,receiver,show offset i+↑(n+t:Nat)+1=offset i+↑(n+t+1:Nat) by omega]
  unfold Ruler.frame
  cases run x (n+t) (offset i+↑(n+t:Nat)) <;>
    cases run x (n+t+1) (offset i+↑(n+t+1:Nat)) <;> simp

theorem prompt (i : Nat) : crossing i<2*unitAt i := by
  have h := (scale i).1
  have e : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  have z : 0<unitAt i := Nat.two_pow_pos _
  unfold crossing;omega

theorem deadline (P : CTS.Program) (w : Word) (i : Nat)
    (l : HiddenTile.Ivy.Fifo.line P w i≠[]) :
    Online.start P w i+crossing i<Online.start P w (i+1) := by
  have := Online.sequence P w i l
  have := prompt i
  omega

end Rule30.TrackChime.Frost.Flight.Stencil
