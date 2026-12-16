import Rule30.PentaTollEastStrikeGridFifoEchoPath
import Rule30.PentaTollEastStrikeGridFifoOrderWarm

/-! One physical high at the last slot, with exact late returns on a
predetermined path. Sampling only slots 6 modulo 7 eliminates protected
field highs and always includes the last slot of a halted input. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 730

def tick (n : Nat) := 3670016*(n/7)+3215284
def dates (n t : Nat) := t=tick n ∨ ∃d,tick n+16<d ∧ t=2^d+tick n

structure Ended {α : Type} (j : Spool.Job α) (n : Nat) (P : Prop) : Prop where
  valid : j.Valid
  size : j.size=Spool.limit n
  reports : ∀t,Plate.alarm.fires (run j.row t) ↔ P ∧ ∃k,n≤k ∧ k<j.size ∧ t=524288*k+69537

variable {α : Type} {j : Spool.Job α} {n k t : Nat} {P : Prop} {x : Row}

theorem clearRow (j : Spool.Job α) : clear j.row := by
  intro i l
  rw [Spool.Job.east _ _ (by omega),decide_eq_false (by omega)]

theorem active (v : j.Valid) (h : Warm.Matches j x) (l : k<j.size) :
    run x (524288*k+69556) (-8)=true ↔ Plate.alarm.fires (run j.row (524288*k+69537)) := by
  rw [run_add,(Warm.turn v h l).1.contact,v.exact]
  constructor
  · exact fun f => ⟨k,l,rfl,f⟩
  rintro ⟨i,_,e,f⟩
  rwa [show k=i by omega]

theorem phase (r : Nat) (a : r%7=6) : (524288*r+69556)%14=2%14 := by
  rw [Nat.add_mod,Nat.mul_mod]
  have z : 524288%14=2 := by decide
  have y : 69556%14=4 := by decide
  rw [y,z]
  omega

theorem past (v : j.Valid) (h : Warm.Matches j x) (s : j.size%7=0)
    (a : k%7=6) (u : j.size≤k) : run x (524288*k+69556) (-8)=false := by
  have g := Anchor.field (Warm.done v h) (524288*(k-j.size)+69556) (-8) (by decide)
  rw [←run_add,Spool.Job.date,
    show 524288*j.size+(524288*(k-j.size)+69556)=524288*k+69556 by omega,
    HiddenTile.Siren.same (s:=2) (phase _ (by omega))] at g
  exact g.trans (by decide +kernel)

theorem Ended.one (e : Ended j n P) (h : Warm.Matches j x) (t : Nat) :
    original x t ↔ P ∧ t=tick n := by
  have b : j.size=7*(n/7+1) := e.size
  constructor
  · rintro ⟨a,f⟩
    let k := t/524288
    have u : t=524288*k+69556 := by unfold k;omega
    have r : k%7=6 := by unfold k;omega
    rw [u] at f
    by_cases l : k<j.size
    · rw [active e.valid h l,e.reports] at f
      obtain ⟨p,i,c,_,z⟩ := f
      exact ⟨p,by unfold tick;omega⟩
    rw [past e.valid h (by omega) r (by omega)] at f
    contradiction
  rintro ⟨p,rfl⟩
  refine ⟨by unfold tick;omega,?_⟩
  let k := 7*(n/7)+6
  have l : k<j.size := by unfold k;omega
  rw [show tick n=524288*k+69556 by unfold tick k;omega,active e.valid h l,e.reports]
  exact ⟨p,k,by unfold k;omega,l,rfl⟩

theorem Ended.alarms (e : Ended j n P) (t : Nat) :
    run j.row t (site t)=true ↔ P ∧ dates n t := by
  rw [all (clearRow _),e.one (fun _ _ => rfl)]
  constructor
  · rintro (⟨p,h⟩|⟨i,d,a,b,g⟩)
    · exact ⟨p,.inl h⟩
    obtain ⟨p,rfl⟩ := (e.one (fun _ _ => rfl) i).mp a
    exact ⟨p,.inr ⟨d,b,g⟩⟩
  rintro ⟨p,h|⟨d,b,g⟩⟩
  · exact .inl ⟨p,h⟩
  exact .inr ⟨tick n,d,(e.one (fun _ _ => rfl) _).mpr ⟨p,rfl⟩,b,g⟩

theorem Ended.listen (e : Ended j n P) (cut : Nat) :
    P ↔ ∃t,cut≤t ∧ run j.row t (site t)=true := by
  rw [late (clearRow _)]
  constructor
  · exact fun p => ⟨_,(e.one (fun _ _ => rfl) _).mpr ⟨p,rfl⟩⟩
  rintro ⟨t,u⟩
  exact ((e.one (fun _ _ => rfl) t).mp u).1

theorem Ended.halt (e : Ended j n P) : Plate.alarm.eventually j.row ↔ P := by
  constructor
  · rintro ⟨t,a⟩
    exact ((e.reports t).mp a).1
  intro p
  refine ⟨_,(e.reports _).mpr ⟨p,n,Nat.le_refl _,?_,rfl⟩⟩
  rw [e.size]
  exact (Spool.enough _).1

theorem Ended.after (e : Ended j n P) (a : run j.row t (site t)=true) :
    524288*n<t ∧ ∃s,s<t ∧ Plate.alarm.fires (run j.row s) := by
  obtain ⟨p,u⟩ := (e.alarms t).mp a
  have l : 524288*n+69537<t := by
    unfold dates tick at u
    rcases u with u|⟨d,b,g⟩
    · omega
    have := Nat.two_pow_pos d
    omega
  refine ⟨by omega,524288*n+69537,l,(e.reports _).mpr ⟨p,n,Nat.le_refl _,?_,rfl⟩⟩
  rw [e.size]
  exact (Spool.enough _).1

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo
