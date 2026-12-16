import Rule30.PentaTollEastStrikeGridFifoEchoPrompt

/-! Why changing the finite Grid prefix cannot implement a universal
halting problem. Every valid installation supplies a finite deadline,
and every simulated source step consumes at least one physical tick. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Deadline
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

variable {α C : Type} {z : Spool.Job α} {x : Row} {t : Nat}
  {step : C → C} {stop : C → Prop} {d : Detector} {c : C}

def pins (x : Row) (n : Nat) := (List.range n).any fun k => run x (524288*k+69556) (-8)

theorem cutoff (e : z.Valid) (h : Warm.Matches z x) (a : Plate.alarm.fires (run x t)) :
    t<524288*z.size := by
  rw [Warm.sameAlarm e h,e.exact] at a
  obtain ⟨k,l,u,_⟩ := a
  omega

theorem compute (e : z.Valid) (h : Warm.Matches z x) :
    pins x z.size=true ↔ Plate.alarm.eventually x := by
  simp only [pins,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨k,l,a⟩
    exact ⟨_,(Warm.sameAlarm e h _).mpr ((Echo.active e h l).mp a)⟩
  rintro ⟨t,a⟩
  rw [Warm.sameAlarm e h,e.exact] at a
  obtain ⟨k,l,u,v⟩ := a
  exact ⟨k,l,(Echo.active e h l).mpr ((e.exact _).mpr ⟨_,l,rfl,v⟩)⟩

theorem byTick (s : Simulation step stop d) (f : s.Rel c x) (a : d.fires (run x t)) :
    ∃k,k≤t ∧ stop (iterateSource step c k) := by
  induction t using Nat.strongRecOn generalizing c x with
  | ind t ih =>
    by_cases b : stop c
    · exact ⟨0,Nat.zero_le _,b⟩
    obtain ⟨r,l,u,h⟩ := s.advance f b
    have q : r≤t := Nat.le_of_not_lt (fun g => h t g a)
    have v : d.fires (run (run x r) (t-r)) := by rw [←run_add,Nat.add_sub_of_le q];exact a
    obtain ⟨k,i,z⟩ := ih (t-r) (by omega) u v
    exact ⟨k+1,by omega,z⟩

theorem horizon (e : z.Valid) (h : Warm.Matches z x) (s : Simulation step stop Plate.alarm)
    (f : s.Rel c x) :
    Halts step stop c ↔ ∃k,k<524288*z.size ∧ stop (iterateSource step c k) := by
  constructor
  · intro u
    obtain ⟨t,a⟩ := (s.correct f).mp u
    obtain ⟨k,l,g⟩ := byTick s f a
    exact ⟨k,Nat.lt_of_le_of_lt l (cutoff e h a),g⟩
  rintro ⟨k,_,u⟩
  exact ⟨k,u⟩

theorem excludes (e : z.Valid) (h : Warm.Matches z x) (s : Simulation step stop Plate.alarm)
    (l : Halts step stop c) (g : ∀k,k<524288*z.size → ¬stop (iterateSource step c k)) :
    ¬s.Rel c x := by
  intro f
  obtain ⟨k,u,r⟩ := (horizon e h s f).mp l
  exact g k u r

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Deadline
