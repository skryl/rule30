import Rule30.TrackRideLane

/-! The register begins at the actual data lane. Site eleven is low
before the transition, so the fixed detector requires no arming. -/
namespace Rule30.TrackRide
open TrackBrake (clock digit view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

variable {x : Row} {d : Nat} {b : Bool}

theorem Line.arrive (h : Line x d b) : Dock (run x (prepare d)) b := by
  have c : clock (2*d+4)+73=prepare d := by unfold clock prepare;omega
  have r := (repetition b (2*d+4)).after 73
  rw [←TrackBrake.again,c,
    show TrackBrake.phase (2*d+4)=false by unfold TrackBrake.phase;rw [decide_eq_false (by omega)]] at r
  refine ⟨h.west,?_⟩
  intro i l a
  by_cases v : i<40
  · have g := congrFun h.west (39-i)
    rw [front,run,show (10:Int)-↑(0:Nat)-↑(39-i:Nat)=-29+↑i-↑(0:Nat) by omega] at g
    rw [g]
    exact (show ∀n : Fin 40,stock (39-n.val)=(card b).testBit n.val by
      cases b <;> decide +kernel) ⟨i,v⟩
  have q := h.clear (prepare d) (↑(i-40:Nat)) (by omega) (by omega)
  rw [tap,duration,show ↑(prepare d+11:Nat)+↑(i-40:Nat)-↑(prepare d)=
    -29+↑i-↑(0:Nat) by omega,r.read _ (by omega)] at q
  rw [q]
  exact (show ∀n : Fin 77,40≤n.val →
      (TrackBrake.iterate (pulse b false) 73 % 2^37).testBit (n.val-40)=(card b).testBit n.val by
      cases b <;> decide +kernel) ⟨i,a⟩ (by dsimp;omega)

theorem empty_before (t n : Nat) (e : n<2*t+1) : TrackBrake.prior stock t n=false := by
  induction t generalizing n with
  | zero => rw [show n=0 by omega];rfl
  | succ t ih => exact TrackBrake.undo_blank ih _ (by omega)

theorem Line.quiet (h : Line x d b) (t : Nat) (l : t<prepare d) :
    run x t 11=false := by
  have r : TrackBrake.west (view (lane d b) t)=TrackBrake.prior stock (prepare d-t) := by
    apply TrackBrake.prior_exact
    funext n
    rw [TrackBrake.west,lane,if_pos (by omega),show (-1-(-1-↑n:Int)).toNat=n by omega,
      ←TrackGraft.prior_compose,Nat.sub_add_cancel (by omega)]
  have m := congrFun r (prepare d-t-1)
  rw [TrackBrake.west,←h.transfer _ _ (by omega),tap,duration,
    show ↑(prepare d+11:Nat)+(-1-↑(prepare d-t-1:Nat))-↑t=(11:Int) by omega,
    empty_before _ _ (by omega)] at m
  exact m

theorem Line.times (h : Line x d b) (t : Nat) :
    alarm.fires (run x t) ↔ t=pivot d+5 ∧ b=false := by
  by_cases l : t<prepare d
  · exact iff_of_false (fun a => Bool.false_ne_true ((h.quiet t l).symm.trans (end_bit a)))
      (fun z => by rw [z.1,duration] at l;omega)
  obtain ⟨s,rfl⟩ : ∃s,t=prepare d+s := ⟨t-prepare d,by omega⟩
  rw [run_add,h.arrive.criterion,duration,Nat.add_assoc,Nat.add_left_cancel_iff]

theorem Line.ready (h : Line x d b) : RightMemory.Ready (run x (pivot d)) (-3) b := by
  rw [duration,run_add]
  exact h.arrive.ready

theorem Line.initial_records (h : Line x d b) :
    let y := run x (TrackRide.pivot d)
    firstY y (-3)=(if b then TrackGraft.code true false++TrackGraft.code true true
      else TrackGraft.code true false) ∧
    TrackBrake.trim (pick (run y 5) (-3) X)=
      (if b then TrackGraft.code false false++TrackGraft.code false true else []) := by
  have e := h.arrive.cells
  have r := h.arrive.ready
  rw [duration,run_add]
  exact ⟨initial_Y r ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩,next_X r e.2.2.2.2⟩

end Rule30.TrackRide
