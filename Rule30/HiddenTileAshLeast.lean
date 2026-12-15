import Rule30.HiddenTileAshWake

/-! The least positive period of the unbroken column is 153004.
A long run of the 101-phase stock excludes every shorter cycle. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Rotor.Front.Pair.Compass (bit stock)
open Fir (view)

def Oscillates (x : Row) (d : Nat) :=
  ∀t,run x (d+t) station=run x t station

variable {x : Row} {p : Bool} {d t u : Nat}

theorem East.armed (q : East p x) : Rearm.Armed (view x (-Rearm.pin 1)) 1 := by
  have z := (Rearm.tile.load q.leg q.2).1
  have f : Rearm.align x (command p)=view x (-Rearm.pin 1) := by
    funext i
    exact congrArg x (Int.add_comm i _)
  rw [f] at z
  exact z

theorem Ready.stock (g : Ready p x) (l : u≤121661) :
    run x (13013+u) station=bit (91+10*↑u) := by
  have q := g.east.1
  have h := q.armed
  have a := passed h.feed rfl (t:=53+u) (by unfold Rearm.elapsed;split <;> omega)
    (by unfold probe Rearm.pin Rearm.stop;omega)
  rw [Fir.view_run,view,Ash.east,Fir.view_run,←run_add,view,
    show (-8690:Int)+(-Rearm.pin 1+probe 1)=station by unfold probe station;omega,
    show 12960+(53+u)=13013+u by omega] at a
  rw [a,Rotor.Front.Pair.Compass.stock]
  exact bit.same (by unfold probe Rearm.pin Rearm.stop;omega)

private theorem align : ∀a : Fin 101,
    (∀i : Fin 16,bit (91+10*(↑a.val+↑i.val))=bit (91+10*↑i.val)) → a.val=0 := by
  decide +kernel

theorem Ready.short (g : Ready p x) (e : Oscillates x d) (l : d≤76502) :
    d%101=0 := by
  apply align ⟨d%101,by omega⟩
  intro i
  have h := e (13013+i.val)
  rw [show d+(13013+i.val)=13013+(d+i.val) by omega,
    g.stock (by omega),g.stock (by omega)] at h
  dsimp only
  rw [←h]
  exact bit.same (by omega)

theorem Oscillates.sub (a : Oscillates x t) (b : Oscillates x d) (l : d≤t) :
    Oscillates x (t-d) := by
  intro i
  rw [←b (t-d+i),←Nat.add_assoc,Nat.add_sub_of_le l,a]

theorem Ready.reduction (g : Ready p x) (b : Oscillates x d) (l : 0<d)
    (h : d≤76502) (a : Oscillates x t) : t%101=0 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases u : t<d
    · exact g.short a (by omega)
    have r := ih (t-d) (by omega) (a.sub b (by omega))
    have s := g.short b h
    omega

theorem Ready.least (g : Ready p x) (e : (p && x 0)=x 0) :
    Oscillates x period ∧ ∀d,0<d → Oscillates x d → period≤d := by
  have f : Oscillates x period := g.repeat e
  refine ⟨f,?_⟩
  intro d l h
  by_cases u : period≤d
  · exact u
  by_cases v : d≤76502
  · have a := g.reduction h l v f
    unfold period at a
    omega
  have b := f.sub h (by omega)
  have a := g.reduction b (by omega) (by unfold period;omega) f
  unfold period at a
  omega

theorem least (p : Bool) :
    Oscillates (start p false) period ∧
      ∀d,0<d → Oscillates (start p false) d → period≤d :=
  (idle p).1.least (idle p).2

end Rule30.HiddenTile.Ash
