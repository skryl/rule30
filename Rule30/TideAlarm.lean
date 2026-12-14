import Rule30.TideMachine

/-!
An alarm using two fixed sites. Stop when their values differ. The
first report occurs exactly at the first visit of the edge to site
zero. The theorem imposes no lifetime bound and makes no assertion
that the edge must eventually reach zero.
-/
namespace Rule30.Tide

def alarm (x : Row) := x 0 ^^ x (-21)

def done (q : State) : Prop := q.mark≤0

def Report (x : Row) (t : Nat) :=
  alarm (run x t)=true ∧ ∀ u<t, alarm (run x u)=false

namespace Board
variable (s : Board) (t : Nat)

theorem read (a : 0≤s.pos t) :
    alarm (run s.x t)=true ↔ s.pos t=0 := by
  have y : substrate t (-21)=substrate t 0 := periodic t 0
  rw [alarm,(s.cut t).before (-21) (by omega),y]
  by_cases h : s.pos t=0
  · have f := (s.cut t).first
    rw [h] at f
    simp [h,f]
  simp [h,(s.cut t).before 0 (by omega)]

theorem quiet (p : 0<s.pos 0) :
    (∀ u<t, alarm (run s.x u)=false) ↔ ∀ u<t, 0<s.pos u := by
  constructor
  · intro h
    have a (v : Nat) (b : v<t) : 0<s.pos v := by
      induction v with
      | zero => exact p
      | succ v ih =>
        have := ih (by omega)
        have := s.speed v
        have d := (s.read (v+1) (by omega)).mpr
        have e := h (v+1) b
        rw [e] at d
        have z : s.pos (v+1) ≠ 0 := fun q => Bool.false_ne_true (d q)
        omega
    exact a
  intro h u l
  have b := h u l
  cases z : alarm (run s.x u)
  · rfl
  have := (s.read u (by omega)).mp z
  omega

theorem first (p : 0<s.pos 0) :
    Report s.x t ↔ s.pos t=0 ∧ ∀ u<t, 0<s.pos u := by
  rw [Report,s.quiet t p]
  have l (g : ∀ u<t, 0<s.pos u) : 0≤s.pos t := by
    cases t with
    | zero => omega
    | succ t =>
      have := g t (by omega)
      have := s.speed t
      omega
  exact ⟨fun h => ⟨(s.read t (l h.2)).mp h.1,h.2⟩,fun h =>
    ⟨(s.read t (l h.2)).mpr h.1,h.2⟩⟩

theorem byTime (p : 0<s.pos 0) :
    (∃ u, u<t ∧ alarm (run s.x u)=true) ↔
      ∃ u, u<t ∧ done (iterateSource State.advance (s.view 0) u) := by
  have h (u : Nat) : done (iterateSource State.advance (s.view 0) u) ↔ s.pos u≤0 := by
    rw [s.invariant,Nat.zero_add];rfl
  constructor
  · rintro ⟨u,l,e⟩
    apply Classical.byContradiction
    intro absent
    apply Bool.false_ne_true
    rw [←e]
    symm
    apply (s.quiet t p).mpr _ u l
    intro k c
    exact Int.lt_of_not_ge (fun q => absent ⟨k,c,(h k).mpr q⟩)
  rintro ⟨u,l,c⟩
  apply Classical.byContradiction
  intro absent
  have g : ∀ k<t, alarm (run s.x k)=false := by
    intro k b
    cases e : alarm (run s.x k)
    · rfl
    exact (absent ⟨k,b,e⟩).elim
  exact (Int.not_lt.mpr ((h u).mp c)) ((s.quiet t p).mp g u l)

theorem exactAlarm (p : 0<s.pos 0) :
    Halts State.advance done (s.view 0) ↔ ∃ u, alarm (run s.x u)=true := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨k,_,e⟩ := (s.byTime (u+1) p).mpr ⟨u,by omega,h⟩
    exact ⟨k,e⟩
  rintro ⟨u,h⟩
  obtain ⟨k,_,e⟩ := (s.byTime (u+1) p).mp ⟨u,by omega,h⟩
  exact ⟨k,e⟩

end Board
end Rule30.Tide
