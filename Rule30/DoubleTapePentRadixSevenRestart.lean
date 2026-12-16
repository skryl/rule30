import Rule30.DoubleTapePentRadixSevenVeto

/-! Every tick of an intervention experiment, including temporal
windows spanning the intervention. The short interval before the next
launch cannot hide an extra alarm. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven

def splice (x z : Row) (k a : Nat) (t : Nat) : Row :=
  if t<period*k+a then run x t else run z (t-(period*k+a))

def Seen (f : Nat → Row) (t : Nat) := ∀u,u<18080 → f (t+u) sensor=beat 0 u

end Rule30.HiddenTile.Holly.Home.Radix.Seven

namespace Rule30.HiddenTile.Holly.Home.Radix.Station
open Seven (splice Seen)

structure Restart (x z : Row) (k a d : Nat) (p : Program) (i j : Value) : Prop where
  original : Ready x p 0 i
  quiet : ∀t,¬found x t
  changed : Ready (run z d) p (k+1) j
  duration : a+d=period
  bound : d≤9063

namespace Restart
variable {x z : Row} {k a d t : Nat} {p : Program} {i j : Value}
  (g : Restart x z k a d p i j)
include g

theorem after (s : Nat) :
    splice x z k a (period*(k+1)+s)=run (run z d) s := by
  have := g.duration
  rw [splice,Nat.mul_succ,if_neg (by omega),←run_add,
    show period*k+period+s-(period*k+a)=d+s by omega]

theorem near (u : Nat) (l : u≤52117) :
    splice x z k a (anchor (k+1)+u) sensor=beat (label j) u := by
  rw [anchor,Nat.add_assoc,g.after]
  exact Station.Ready.hears g.changed 0 u l

theorem early (e : t<period*(k+1)) (h : Seen (splice x z k a) t) : False := by
  have b := g.duration
  have c := g.bound
  by_cases f : t+18080≤period*k+a
  · apply g.quiet t
    intro u l
    have r := h u l
    rwa [splice,if_pos (by omega)] at r
  by_cases l : anchor (k+1)≤t+17745
  · let v := anchor (k+1)-t
    have w : t+v=anchor (k+1) := by unfold v anchor;omega
    have s : 0<v := by unfold v anchor;omega
    apply conflict (label j) (d:=v) s
    · intro r
      rw [←h _ (by omega),←Nat.add_assoc,w,g.near _ (by omega)]
    intro m
    rw [←h _ (by omega),show t+(v-63)=period*(k+1)+902 by unfold anchor at w;omega,g.after]
    exact (Station.Ready.round g.changed).blank
  have h₁ : anchor k≤t ∧ t≤anchor k+51791 ∧ t+326<period*k+a := by
    unfold anchor period at *
    omega
  have u := sync (label (state (maps p) 0 i k)) (t-anchor k) (by
    intro r
    have s := h (319+r.val) (by omega)
    rw [splice,if_pos (by omega)] at s
    rw [←Station.Ready.hears g.original k _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le h₁.1]
    exact s)
  exact g.quiet (anchor k) ((Station.Ready.vertical g.original _).mpr
    ⟨k,rfl,distinct _ _ u.2⟩)

theorem vertical (t : Nat) :
    Seen (splice x z k a) t ↔ ∃r,t=anchor (k+1+r) ∧
      state (maps p) (k+1) j r=4 := by
  by_cases l : t<period*(k+1)
  · constructor
    · exact fun h => False.elim (g.early l h)
    rintro ⟨r,u,_⟩
    rw [anchor,Nat.mul_add] at u
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have v : Seen (splice x z k a) (period*(k+1)+s) ↔ found (run z d) s := by
    simp only [Seen,found,Nat.add_assoc,g.after]
  rw [v,Station.Ready.vertical g.changed]
  apply exists_congr
  intro r
  rw [anchor,anchor,Nat.mul_add period (k+1) r,Nat.add_assoc,Nat.add_left_cancel_iff]

theorem spatial (t : Nat) :
    detector.fires (splice x z k a t) ↔ ∃r,t=anchor (k+1+r) ∧
      state (maps p) (k+1) j r=4 := by
  by_cases l : t<period*(k+1)
  · constructor
    · intro h
      by_cases m : t<period*k+a
      · rw [splice,if_pos m] at h
        exact False.elim (g.quiet t (confirmed h))
      rw [splice,if_neg m] at h
      apply False.elim
      apply g.early l
      intro u s
      rw [splice,if_neg (by omega),
        show t+u-(period*k+a)=t-(period*k+a)+u by omega]
      exact confirmed h u s
    rintro ⟨r,u,_⟩
    rw [anchor,Nat.mul_add] at u
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [g.after,Station.Ready.spatial g.changed]
  apply exists_congr
  intro r
  rw [anchor,anchor,Nat.mul_add period (k+1) r,Nat.add_assoc,Nat.add_left_cancel_iff]

end Restart
end Rule30.HiddenTile.Holly.Home.Radix.Station

namespace Rule30.HiddenTile.Holly.Home.Radix.Seven

structure Restart (x z : Row) (k a d : Nat) (p : Script) (i j : Value) : Prop where
  original : Ready x p 0 i
  quiet : ∀t,¬found x t
  changed : Ready (run z d) p (k+1) j
  duration : a+d=period
  bound : d≤9063

namespace Restart
variable {x z : Row} {k a d t : Nat} {p : Script} {i j : Value}
  (g : Restart x z k a d p i j)
include g

theorem station : Station.Restart x z k a d (stream p) i j :=
  ⟨g.original,g.quiet,g.changed,g.duration,g.bound⟩

theorem after (s : Nat) :
    splice x z k a (period*(k+1)+s)=run (run z d) s := g.station.after s

theorem near (u : Nat) (l : u≤52117) :
    splice x z k a (anchor (k+1)+u) sensor=beat (label j) u := g.station.near u l

theorem early (e : t<period*(k+1)) (h : Seen (splice x z k a) t) : False := g.station.early e h

theorem vertical (t : Nat) :
    Seen (splice x z k a) t ↔ ∃r,t=anchor (k+1+r) ∧
      state (Station.maps (stream p)) (k+1) j r=4 := g.station.vertical t

theorem spatial (t : Nat) :
    detector.fires (splice x z k a t) ↔ ∃r,t=anchor (k+1+r) ∧
      state (Station.maps (stream p)) (k+1) j r=4 := g.station.spatial t

end Restart
end Rule30.HiddenTile.Holly.Home.Radix.Seven
