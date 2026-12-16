import Rule30.FlareMountCone

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

/-- Every marked parent creates at least one marked high for
every possible rotation of its appended word. -/
def Robust (p : Program) (f : Mask p) := ∀ i, f i=true →
  ∀ e : Phase p, sees p e.val f (p.rules i)=true

def Covers (p : Program) (f : Mask p) :=
  ∀ i, (p.rules i).length%p.size≠0 → f i=true

variable {p : Program} {f : Mask p} {a : Nat} {w : Word}

theorem inherited (g : Robust p f) (h : sees p a f w=true) (e : Nat) :
    sees p e f (emit p a w)=true := by
  induction w generalizing a e with
  | nil => simp [sees] at h
  | cons b v ih =>
    rw [emit,splitWord]
    rw [sees,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨rfl,u⟩|u
    · have z : e%p.size=(phase p e).val%p.size :=
        (Nat.mod_eq_of_lt (phase p e).isLt).symm
      rw [if_pos rfl,samePhase z,g _ u (phase p e),Bool.true_or]
    rw [ih u,Bool.or_true]

theorem enduring (g : Robust p f) (h : sees p a f w=true) (t : Nat) :
    ¬halted (rows p a w t) := by
  induction t using Nat.strongRecOn generalizing a w with
  | ind t ih =>
    by_cases u : t<w.length
    · exact prior p a u
    have v : 0<w.length := by cases w <;> simp_all [sees]
    have z := ih (t-w.length) (by omega) (inherited g h (a+w.length))
    rw [←thenRows,Nat.add_sub_of_le (by omega)] at z
    exact z

theorem capture (g : Robust p f) (c : Covers p f) : Traps p := by
  rintro i b v ⟨j,h⟩
  have e : phase p i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have y : sees p i.val f (true::v)=true := by rw [sees,e,c _ b];rfl
  exact enduring g y j (by rw [rows,start,e];exact h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
