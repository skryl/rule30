import Rule30.DoubleTapePentFlashPin

/-!
The detector works on every prefix of any binary word, including
arbitrary on-pin substitutions. With the original literals the
same statements hold on an ordinary unedited orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Two.Feedback
set_option Elab.async false

def Events (w : List Bool) (s q : State) (t : Nat) :=
  ∃ i,i<w.length ∧ t=6201*i+1053 ∧ label (Five.eval (w.take (i+1)) (label s))=q

variable {x : Row} {s q : State} {p : Stream} {i n t : Nat}

theorem Events.cons (b : Bool) (w : List Bool) (s q : State) (t : Nat) :
    let r := label (Five.act b (label s))
    Events (b::w) s q t ↔ (t=1053 ∧ r=q) ∨ 6201≤t ∧ Events w r q (t-6201) := by
  dsimp only
  constructor
  · rintro ⟨j,h,e,g⟩
    rw [List.length_cons] at h
    cases j with
    | zero => exact Or.inl ⟨e,g⟩
    | succ j =>
      refine Or.inr ⟨by omega,j,by omega,by omega,?_⟩
      rw [unlabel];exact g
  rintro (⟨rfl,g⟩|⟨l,j,m,e,g⟩)
  · exact ⟨0,by simp,rfl,g⟩
  rw [unlabel] at g
  exact ⟨j+1,by rw [List.length_cons];omega,by omega,g⟩

theorem driven (m : binary p) (w : List Bool) (r : Ready p n i x s)
    (eq : i+w.length=n) (q : State) (t : Nat) :
    (alarm 5 q).fires (Word.drive w x t) ↔ Events w s q t := by
  induction w generalizing x i s t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at eq
    subst i
    rw [Word.drive]
    have e : End (run x 0) s := r.end
    exact iff_of_false (exclude e (by omega)) (by simp [Events])
  | cons b w ih =>
    rw [List.length_cons] at eq
    have lt : i<n := by omega
    obtain ⟨a,h⟩ := m i
    have d := r.current lt
    rw [h] at d
    have z : Ready p n (i+1) (run (Word.write x b) 5668) (label (Five.act b (label s))) :=
      Word.written (a:=a) d r.2 b
    have c := Events.cons b w s q t
    dsimp only at c
    rw [Word.drive,c]

    split
    · have v := emitted (v:=literal a) d r.2 (k:=5) rfl
      rw [show elapsed 5=1053 by rfl] at v
      rw [v.window (by omega) (by omega)]
      exact iff_of_false (by omega) (by omega)
    split
    · rw [lit_read m r lt h b (by omega)]
      constructor
      · rintro ⟨e,y⟩;exact Or.inl ⟨by omega,y⟩
      rintro (⟨e,y⟩|⟨l,_⟩)
      · exact ⟨by omega,y⟩
      omega
    rw [ih z (by omega) (t-6201)]
    simp [show 6201≤t by omega,show t≠1053 by omega]

def literals (w : List Bool) (s : State) := input (Word.program w) w.length s

theorem substitute (v w : List Bool) (l : v.length=w.length) (s q : State) (t : Nat) :
    (alarm 5 q).fires (Word.drive w (literals v s) t) ↔ Events w s q t :=
  driven (p:=Word.program v) (fun _ => ⟨_,rfl⟩) w (ready _ _ _) (by omega) _ _

theorem command (w : List Bool) (s : State) (h : i<w.length) :
    run (literals w s) (6201*i+533) (-249)=w[i] := by
  have a := prepared (Word.program w) w.length s (Nat.le_of_lt h)
  rw [Word.clock] at a
  have d := a.current h
  rw [Word.at_index w h] at d
  rw [run_add]
  exact pin (b:=w[i]) d a.2

theorem unedited (w : List Bool) (s : State) (t : Nat) :
    Word.drive w (literals w s) t=run (literals w s) t :=
  Word.no_change w _ (fun _ h => command w s h) _

theorem ordinary (w : List Bool) (s q : State) (t : Nat) :
    (alarm 5 q).fires (run (literals w s) t) ↔ Events w s q t := by
  rw [←unedited]
  exact substitute w w rfl _ _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
