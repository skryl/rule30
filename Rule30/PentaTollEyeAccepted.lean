import Rule30.PentaTollEyeRound

/-! Eventual and recurrent alarms from order alone. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row}
variable (o : Ordered u x) (e : u.fits x)
include o e

theorem Ordered.sound (a : plate.eventually x) :
    ∃k,Triad.output u.p u.s k=true := by
  obtain ⟨t,b⟩ := a
  obtain ⟨i,_,f⟩ := (u.realAlarm e t).mp b
  obtain ⟨j,n,g⟩ := o.round e (i+1)
  obtain ⟨k,_,r⟩ := g.early i g.lower f
  exact ⟨k,r⟩

theorem Ordered.detected (k : Nat) (a : Triad.output u.p u.s k=true) :
    ∃t,k≤t ∧ plate.fires (run x t) := by
  obtain ⟨j,n,g⟩ := o.round e k
  obtain ⟨i,l,_,f⟩ := (g.traced e).mp a
  have := g.lower
  have := Nat.le_mul_of_pos_left i u.pos
  exact ⟨anchor (u.D*i),by unfold anchor period;omega,(u.realAlarm e _).mpr ⟨i,rfl,f⟩⟩

theorem Ordered.accepted :
    plate.eventually x ↔ ∃k,Triad.output u.p u.s k=true := by
  refine ⟨o.sound e,?_⟩
  rintro ⟨k,a⟩
  obtain ⟨t,_,f⟩ := o.detected e k a
  exact ⟨t,f⟩

theorem Ordered.repeated :
    (∀n,∃t,n≤t ∧ sparse (run x) t) ↔ ∃k,Triad.output u.p u.s k=true := by
  constructor
  · intro g
    obtain ⟨t,_,b⟩ := g 0
    exact o.sound e ⟨t,((u.every e t).1).mp b⟩
  intro a n
  obtain ⟨k,b⟩ := Triad.complete ((Triad.correct _ _).mp a)
  obtain ⟨t,l,f⟩ := o.detected e (k+n) (b _ (by omega))
  exact ⟨t,by omega,((u.every e t).1).mpr f⟩

theorem Ordered.reverse (i : Nat) :
    ∃k, (received u x 0 i).IsPrefix (Triad.beginAt u.s ++ sentOut u x 0 k) := by
  obtain ⟨j,n,g⟩ := o.round e i
  refine ⟨u.D*j,?_⟩
  have b := g.total
  unfold Matched at b
  rw [←b]
  have := g.lower
  obtain ⟨d,a⟩ := Nat.exists_eq_add_of_le (show i≤j+n by omega)
  rw [a,received,merge]
  exact ⟨_,rfl⟩

end Rule30.Penta.Toll.Eye
