import Rule30.DoubleRelayBobbinTrackRetryColumnBadge

/-! No flight clock or calibration. Two one-column classifiers start
together. The verdict uses the second only if the first reads 110.
When both sites coincide, a single classifier gives the full trit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

def Observe (x : Row) (c e : Int) (b : Option Bool) :=
  ∃f, Signal x c f ∧
    if f=.pass then ∃g,Signal x e g ∧ b=(if g=.pass then none else some false)
    else b=(if c=e ∧ f=.long then some false else some true)

theorem Observe.unique {x : Row} {c e : Int} {b u : Option Bool}
    (h : Observe x c e b) (v : Observe x c e u) : b=u := by
  obtain ⟨f,h,r⟩ := h
  obtain ⟨g,v,s⟩ := v
  rw [←h.unique v] at s
  by_cases l : f=.pass
  · rw [if_pos l] at r s
    obtain ⟨i,a,rfl⟩ := r
    obtain ⟨k,d,rfl⟩ := s
    rw [a.unique d]
  rw [if_neg l] at r s
  exact r.trans s.symm

theorem one {x : Row} {c : Int} {b : Option Bool} :
    Observe x c c b ↔
      Signal x c (match b with | none => .pass | some true => .short | some false => .long) := by
  constructor
  · rintro ⟨f,h,v⟩
    cases f with
    | short => simp at v;subst b;exact h
    | long => simp at v;subst b;exact h
    | pass =>
      rw [if_pos rfl] at v
      obtain ⟨g,p,rfl⟩ := v
      rw [←h.unique p,if_pos rfl]
      exact h
  intro h
  cases b with
  | none => exact ⟨.pass,h,by rw [if_pos rfl];exact ⟨.pass,h,rfl⟩⟩
  | some b =>
    cases b
    · exact ⟨.long,h,by simp⟩
    exact ⟨.short,h,by simp⟩

theorem empty_test {x : Row} {c e : Int} :
    Observe x c e none ↔ Mark x c ∧ Mark x e := by
  constructor
  · rintro ⟨f,h,v⟩
    split at v
    next z =>
      obtain ⟨g,p,y⟩ := v
      split at y
      next r => subst f;subst g;exact ⟨signal_pass.mp h,signal_pass.mp p⟩
      contradiction
    split at v <;> contradiction
  rintro ⟨h,p⟩
  exact ⟨.pass,signal_pass.mpr h,by rw [if_pos rfl];exact ⟨.pass,signal_pass.mpr p,rfl⟩⟩

theorem observe_view (x : Row) (T a : Nat) (c e : Int) (b : Option Bool) :
    Observe (run (view x T) a) c e b ↔ Observe (run x a) (c+↑T) (e+↑T) b := by
  have h : c+↑T=e+↑T ↔ c=e := by omega
  simp only [Observe,signal_view,h]

variable (q : Panel)

def port (i : Nat) := q.source-↑(reach q i)

theorem shared (j : Nat) :
    port q (j+1)=port q (j+2) ↔
      q.distance (j+1)%2=1 ∧ q.distance (j+2)=q.distance (j+1)+1 := by
  have := distance q (j+1)
  have h : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  unfold port reach
  omega

theorem low_block {x : Row} {j a : Nat} (h : q.touch x (j+2)) (l : a≤reach q (j+1)) :
    Observe (run x a) (port q (j+1)) (port q (j+2)) (some false) := by
  have z := distance q (j+1)
  have m : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  have p := blocking q h (by unfold reach at *;omega : a≤reach q (j+2))
  by_cases g : port q (j+1)=port q (j+2)
  · rw [g,one]
    have y := (shared q j).mp g
    rw [block,if_neg (by unfold reach;omega)] at p
    exact p
  refine ⟨.pass,passing q h.1 l (by unfold port reach at *;omega),?_⟩
  rw [if_pos rfl]
  exact ⟨_,p,by unfold block;split <;> rfl⟩

theorem high_block {x : Row} {j a : Nat} (h : q.touch x (j+1)) (l : a≤reach q (j+1)) :
    Observe (run x a) (port q (j+1)) (port q (j+2)) (some true) := by
  have m := shared q j
  refine ⟨_,blocking q h l,?_⟩
  unfold block
  split
  · simp
  next z =>
    have := distance q (j+1)
    have b : port q (j+1)≠port q (j+2) := fun v => by
      have := m.mp v
      unfold reach at z
      omega
    simp [b]

theorem observe (j r k a : Nat) (w : Word) (l : a≤reach q (j+1)) :
    Observe (run (send q j (r+1) k (q.deck j w)) a) (port q (j+1)) (port q (j+2)) w.head? := by
  cases w with
  | nil =>
    have m : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
    have y := Coupler.Surge.length q (j+2) (1+(r+1))
    rw [show j+2+(1+(r+1))=j+3+(r+1) by omega] at y
    have h := clear q j (r+1) k
    exact empty_test.mpr ⟨signal_pass.mp (passing q h l (by unfold reach;omega)),
      signal_pass.mp (passing q h (by unfold reach at *;omega) (by unfold reach;omega))⟩
  | cons b w =>
    cases b
    · exact low_block q (low ..) l
    exact high_block q (high ..) l

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
