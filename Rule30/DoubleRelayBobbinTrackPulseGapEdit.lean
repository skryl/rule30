import Rule30.DoubleRelayBobbinTrackPulseGapRead

/-! A single edit can be made on any primary visit, including an
arbitrarily late one. The real gate is already on the ordinary row
when the three-sample marker completes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
set_option Elab.async false

def write (x : Row) (c : Bool) : Row := fun i => if i=3 then c else x i
def fill (x y : Row) : Row := fun i => if i<3 then x i else y i

def trial (x : Row) (s : Nat) (y : Row) (t : Nat) :=
  if t<s then run x t else run y (t-s)

def changed (x : Row) (t : Nat) (c : Bool) := trial x (t+2) (write (run x (t+2)) c)
def fresh (x : Row) (t : Nat) (y : Row) := trial x t (fill (run x t) y)

variable {x y : Row} {p : Plan} {s t : Nat}

theorem trial.early (l : s<t) : trial x t y s=run x s := if_pos l

theorem trial.after (l : t≤s) : trial x t y s=run y (s-t) :=
  if_neg (by omega)

theorem trial.atDate (x : Row) (t : Nat) (y : Row) : trial x t y t=y := by
  rw [after (Nat.le_refl _),Nat.sub_self,run]

theorem trial.next (l : s+1≠t) : trial x t y (s+1)=step (trial x t y s) := by
  by_cases u : s<t
  · rw [early u,early (by omega),run]
  rw [after (by omega),after (show t≤s by omega),
    show s+1-t=s-t+1 by omega,run]

theorem trial.step (a : ∀i,i<3 → y i=run x t i) (s : Nat) (i : Int) (l : i≤2) :
    trial x t y (s+1) i=Rule30.step (trial x t y s) i := by
  by_cases e : s+1=t
  · subst t
    rw [atDate,early (by omega),a i (by omega),run]
  rw [next e]

theorem trial.follows (v : p.port t) (a : ∀i,i<3 → y i=run x t i) :
    p.Follows (trial x t y) := by
  refine ⟨step a,?_⟩
  intro i l j _
  have e : i+1≠t := fun h => l (h.symm ▸ v)
  rw [next e]

theorem trial.installed (g : p.Installed x) (a : ∀i,i<3 → y i=run x t i) :
    p.Installed (trial x t y 0) := by
  cases t with
  | zero =>
    rw [atDate]
    exact ⟨fun j => (a _ (by omega)).trans (g.1 j),
      (a _ (by decide)).trans g.2.1,(a _ (by decide)).trans g.2.2⟩
  | succ t => rwa [early (by omega),run]

theorem untouched (x : Row) (t : Nat) (c : Bool) (i : Int) (l : i≠3) :
    changed x t c (t+2) i=run x (t+2) i := by
  rw [changed,trial.atDate,write,if_neg l]

theorem alternate (g : p.Installed x) (a : p.ask t=true) (c : Bool) :
    p.Follows (changed x t c) ∧ p.Installed (changed x t c 0) ∧
    mark (changed x t c) t ∧ changed x t c (t+3) 2=c := by
  have u (i : Int) (l : i<3) : write (run x (t+2)) c i=run x (t+2) i :=
    if_neg (by omega)
  have h : p.Follows (changed x t c) := trial.follows (Or.inr ⟨t,a,rfl⟩) u
  have w : p.Installed (changed x t c 0) := trial.installed g u
  refine ⟨h,w,(h.announcement w t).mpr (Or.inl a),?_⟩
  rw [h.pin w a,changed,trial.atDate,write,if_pos rfl]

theorem inject (g : p.Installed x) (a : p.ask t=true) (y : Row) :
    p.Follows (fresh x t y) ∧ p.Installed (fresh x t y 0) ∧
    mark (fresh x t y) t ∧ fresh x t y (t+2) 3=data y ∧ fresh x t y (t+3) 2=data y := by
  have u (i : Int) (l : i<3) : fill (run x t) y i=run x t i := if_pos l
  have h : p.Follows (fresh x t y) := trial.follows (Or.inl a) u
  have w : p.Installed (fresh x t y 0) := trial.installed g u
  have e : fresh x t y (t+2) 3=data y := by
    rw [show t+2=t+1+1 by omega,fresh,trial.next (by omega)]
    have z := h.compute w a
    unfold fresh at z
    rw [z,trial.atDate]
    rfl
  exact ⟨h,w,(h.announcement w t).mpr (Or.inl a),e,(h.pin w a).trans e⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Plan
