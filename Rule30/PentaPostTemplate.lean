import Rule30.PentaPostWindow

/-! A finite spacetime test can be imitated on an immortal
literal input. Both the test and the existing eastern hardware
are arbitrary. -/
namespace Rule30.Penta.Post.Entrance
set_option Elab.async false

abbrev View (k H : Nat) := Fin (H+1) → Fin (k+1) → Bool

def view (k H : Nat) (x : Row) (i : Int) (d : Nat) : View k H :=
  fun t z => run x (d+t.val) (i-↑z.val)

variable {rows : Signal → Row} {i : Int} {D n k H : Nat}

theorem imitate (h : Open rows i D n) (l : k+2*H+1<n)
    (y : Row) (j : Int) (d : Nat) :
    ∃u, (¬Halts CTS.next CTS.halted (CTS.initial Literal.repeatOne (word n u))) ∧
      view k H (rows u) i (D+H)=view k H y j d := by
  obtain ⟨u,f,a⟩ := copy h (run y d) j k H l
  refine ⟨u,f,?_⟩
  funext t z
  have g := a t.val (by omega) (-↑z.val) (by omega) (by omega)
  rw [←run_add,←Int.sub_eq_add_neg,←Int.sub_eq_add_neg] at g
  exact g

theorem template (h : Open rows i D n) (l : k+2*H+1<n)
    (test : View k H → Prop) (A : Nat) (a : A≤D+H) :
    ¬∀u,(∃d≥A,test (view k H (rows u) i d)) ↔
      Halts CTS.next CTS.halted (CTS.initial Literal.repeatOne (word n u)) := by
  intro rule
  have f := (rule (fun _ => false)).mpr (by rw [zero];exact Literal.empty ..)
  obtain ⟨d,_,v⟩ := f
  obtain ⟨u,g,s⟩ := imitate h l _ _ d
  exact g ((rule u).mp ⟨D+H,a,by rw [s];exact v⟩)

end Rule30.Penta.Post.Entrance
