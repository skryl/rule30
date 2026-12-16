import Rule30.PentaTollEastStrikeGridFifoEchoSix

/-! Six moving taps and a single four-cell footprint let a listener join
arbitrarily late. Every positive match is a physical translated copy of
the final contact on that same orbit. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 700

def dates (n t : Nat) := ∃d,goal d=tick n ∧ tick n+17<d ∧ t=2^d+tick n

variable {α : Type} {z : Spool.Job α} {n p t : Nat} {P : Prop}

theorem present (e : Ended z n P) (a : p%3670016=3215284) :
    front (run z.row p) (-8) ↔ P ∧ p=tick n := by
  constructor
  · intro h
    exact (e.one (fun _ _ => rfl) _).mp ⟨a,h.2.1⟩
  intro u
  have r := ((e.one (fun _ _ => rfl) _).mpr u).2
  let k := 7*(n/7)+6
  have l : k<z.size := by rw [e.size];unfold k Spool.limit;omega
  have s : p=524288*k+69537+19 := by rw [u.2];unfold tick k;omega
  rw [s,run_add] at r ⊢
  apply ready _ r
  have w := e.valid.each l
  rw [run_add]
  apply w.2
  have f := w.1.contact
  rw [Spool.Job.slot,←run_add] at f
  rw [←run_add,show 524288*k+69537+19=524288*k+69556 by omega,f] at r
  exact r

theorem signal (e : Ended z n P) (t : Nat) :
    heard z.row t ↔ P ∧ dates n t := by
  rw [replay (clearRow _)]
  constructor
  · rintro ⟨d,a,b,u⟩
    obtain ⟨p,h⟩ := (present e (p:=goal d) (by unfold goal;omega)).mp u
    rw [h] at a b
    exact ⟨p,d,h,a,b⟩
  rintro ⟨p,d,h,a,b⟩
  refine ⟨d,by rw [h];exact a,by rw [h];exact b,?_⟩
  exact (present e (p:=goal d) (by unfold goal;omega)).mpr ⟨p,h⟩

theorem listen (e : Ended z n P) (cut : Nat) : P ↔ ∃t,cut≤t ∧ heard z.row t := by
  constructor
  · intro u
    obtain ⟨d,h,a,b⟩ := visits (p:=tick n) (by unfold tick;omega) cut
    exact ⟨_,b,(signal e _).mpr ⟨u,d,h,a,rfl⟩⟩
  rintro ⟨t,_,a⟩
  exact ((signal e t).mp a).1

theorem later (e : Ended z n P) (u : heard z.row t) :
    tick n<t ∧ 524288*n<t ∧ ∃s,s<t ∧ Plate.alarm.fires (run z.row s) := by
  obtain ⟨p,d,h,_,b⟩ := (signal e _).mp u
  have l : tick n<t := by rw [b];have := Nat.two_pow_pos d;omega
  have f := e.after ((e.alarms (tick n)).mpr ⟨p,.inl rfl⟩)
  obtain ⟨s,i,j⟩ := f.2
  exact ⟨l,Nat.lt_trans f.1 l,s,Nat.lt_trans i l,j⟩

theorem order (w : List Bool) (t : Nat) :
    heard (Order.encoding.row w) t ↔ Stops Order.program w ∧ dates (Order.compile w).length t := by
  rw [Order.built]
  exact signal (orderEnd w) t

theorem growth (a : Growth.Table) (w : List Bool) (t : Nat) :
    heard (Uniform.encoding.row w) t ↔ Stops (Growth.program a) w ∧ dates w.length t := by
  rw [Uniform.built]
  exact signal (programEnd _ _ (Growth.correct a w)) t

theorem lateOrder (w : List Bool) (cut : Nat) :
    Stops Order.program w ↔ ∃t,cut≤t ∧ heard (Order.encoding.row w) t := by
  rw [Order.built]
  exact listen (orderEnd w) cut

theorem lateGrowth (a : Growth.Table) (w : List Bool) (cut : Nat) :
    Stops (Growth.program a) w ↔ ∃t,cut≤t ∧ heard (Uniform.encoding.row w) t := by
  rw [Uniform.built]
  exact listen (programEnd _ _ (Growth.correct a w)) cut

theorem lateUniform (w : List Bool) (cut : Nat) :
    Stops Tag.program w ↔ ∃t,cut≤t ∧ heard (Uniform.encoding.row w) t := by
  rw [Uniform.built]
  exact listen (programEnd _ _ (Uniform.correct w)) cut

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
