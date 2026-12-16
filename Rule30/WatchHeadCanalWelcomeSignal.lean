import Rule30.WatchHeadCanalWelcomeAdmit

/-! The station sits 73 sites from the fixed output. A qualified
event at any date produces a three-high alarm at the output.
This theorem is independent of the sender and launch schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
open Quick.Seven.Library
open Tow.Chime (beat trip noTrip)

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000

variable {x : Row} {t : Nat}

theorem Hit.before (h : Hit x 73) (u : Nat) (l : u<226) :
    run x u 0=Steer.wall (139+25*↑u) 0 := by
  by_cases a : u<57
  · rw [←Steer.run_wall]
    exact light_cone (fun i _ _ => h.lower _ (by omega))
  let n := (u-57)/65
  let d := (u-57)%65
  have g : n≤2 ∧ d<65 ∧ u=57+65*n+d ∧ (0<2-n ∨ d<39) := by unfold n d;omega
  have p := h.packet.repeat n
  change Steer.Present (run (run x 57) (65*n)) (73-16+(-19)*↑n) false at p
  rw [show (73:Int)-16+(-19)*↑n=19*↑(2-n+1:Nat) by omega] at p
  have q := Tow.Chime.near p g.2.1 g.2.2.2
  rw [←run_add,←run_add,←Nat.add_assoc,g.2.2.1.symm] at q
  rw [q]
  unfold Steer.wall Steer.base
  congr 2
  omega

theorem Hit.arrives (h : Hit x 73) :
    run x 226 0=true ∧ trip (fun u => run x u 0) 215 := by
  have p := h.packet.repeat 2
  change Steer.Present (run (run x 57) 130) 19 false at p
  rw [←run_add] at p
  have q := (Tow.Chime.change p).1
  rw [←run_add] at q
  refine ⟨q,?_,?_,q⟩
  · dsimp only;rw [h.before _ (by decide)];decide
  dsimp only;rw [h.before _ (by decide)];decide

theorem Admit.signal (h : Admit x 73 t) :
    trip (fun u => run x u 0) (t+215) ∧ Solo.Gate.heard x := by
  have e := h.hit.arrives.2
  have q : trip (fun u => run x u 0) (t+215) := by
    simpa only [trip,←run_add,Nat.add_assoc] using e
  exact ⟨q,_,q⟩

theorem Admit.first (h : Admit x 73 t) (a : ∀s<t,run x s 0=beat s) :
    (∀s<t+226,run x s 0=beat s) ∧ run x (t+226) 0=true ∧ beat (t+226)=false ∧
    ∀s<t+215,¬trip (fun u => run x u 0) s := by
  have e := h.due
  unfold phase at e
  have m (s : Nat) (l : s<t+226) : run x s 0=beat s := by
    by_cases b : s<t
    · exact a s b
    rw [show s=t+(s-t) by omega,run_add,h.hit.before _ (by omega)]
    unfold beat Steer.wall Steer.base
    congr 2
    omega
  refine ⟨m,by rw [run_add];exact h.hit.arrives.1,?_,?_⟩
  · apply Eq.trans _ (show Steer.wall (19+25*39) 0=false by decide)
    unfold beat Steer.wall Steer.base
    congr 2
    omega
  intro s l q
  apply noTrip s
  exact ⟨(m _ (by omega)).symm.trans q.1,
    (m _ (by omega)).symm.trans q.2.1,(m _ (by omega)).symm.trans q.2.2⟩

theorem Admit.anyEast (h : Admit x 73 t) (y : Row)
    (e : ∀i≤74,y i=run x t i) :
    Hit (run y 65) 54 ∧ trip (fun u => run y u 0) 215 := by
  have g : Hit y 73 := by
    constructor
    · exact fun i l => (e _ (by omega)).trans (h.hit.lower _ l)
    intro i hi
    rw [e _ (by omega)]
    exact h.hit.flag _ hi
  exact ⟨g.next,g.arrives.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Welcome
