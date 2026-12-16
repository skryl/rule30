import Rule30.PentaSwitchOrbit

/-! A toggle at the first generated head changes the adaptive clock.
The observer receives only the movie. Its entire suffix, including
the order and values of mask requests, follows the switched CTS. -/
namespace Rule30.Penta.Switch
open Needle (Stamp)
set_option Elab.async false

/-- A description for the proof. The reader does not consult this function. -/
def route (b f : Bool) (k : Nat) := if k<2 then b else b ^^ f
def stamp (p b f : Bool) (k : Nat) := calendar p (route b f k) k

theorem boundary (p b f : Bool) (k : Nat) :
    stamp p b f (k+1)=calendar p (route b f k) (k+1) := by
  by_cases c : k=1
  · subst k
    exact (firstDate p _).trans (firstDate p _).symm
  rw [stamp,route,route]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem headEq (p b f : Bool) (i : Fin 6) :
    let q := route b f i.val
    view (branch p b f) (calendar p q i.val).date i.val=
    view (run (row p q)) (calendar p q i.val).date i.val := by
  dsimp only
  rw [route]
  split
  · next l => exact before p _ _ _ _ ((onset p b i).1.mpr l)
  next l =>
    have z := onset p (b ^^ f) i
    exact aligned p b f i (by omega) _ (by omega) z.2

theorem maskEq (p b f : Bool) (i : Fin 5) (j : Nat)
    (h : (stamp p b f i.val).extent≤j) (l : j<(stamp p b f (i.val+1)).extent) :
    let q := route b f i.val
    view (branch p b f) (maskDate p q i.val) j=view (run (row p q)) (maskDate p q i.val) j := by
  dsimp only
  rw [boundary] at l
  rw [route] at l ⊢
  split
  · next c => exact before p _ _ _ _ ((maskOnset p b i).mpr c)
  next c =>
    rw [if_neg c] at l
    have z : (calendar p (b ^^ f) (i.val+1)).extent≤6 :=
      (active p _ ⟨i.val+1,by omega⟩).2
    have r : i.val≤(stamp p b f i.val).extent := Nat.le_add_right ..
    refine aligned p b f ⟨j,by omega⟩ (by dsimp;omega) _ ?_ ?_
    · have := maskOnset p (b ^^ f) i;omega
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt l)) (Nat.dvd_mul_left _ _)

theorem advance (p b f : Bool) (i : Fin 5) :
    Needle.advance (program p) (view (branch p b f)) i.val (stamp p b f i.val)=
      stamp p b f (i.val+1) := by
  let q := route b f i.val
  let z := stamp p b f i.val
  let v := Needle.write (program p) (view (run (row p q))) i.val z
  have a : Needle.advance (program p) (view (run (row p q))) i.val z=stamp p b f (i.val+1) := by
    rw [boundary,←date p q ⟨i.val+1,by omega⟩]
    change Needle.advance _ _ _ (calendar p q i.val)=_
    rw [←date p q ⟨i.val,by omega⟩]
    rw [observer,initialMode];rfl
  have e : Needle.write (program p) (view (branch p b f)) i.val z=v := by
    unfold v
    rw [Needle.write,Needle.write,Needle.head,Needle.head]
    exact congrArg (Veil.issue (program p) i.val) (headEq p b f ⟨i.val,by omega⟩)
  have c : z.extent+v.length=(stamp p b f (i.val+1)).extent :=
    congrArg Needle.Stamp.extent a
  have g (j : Nat) (l : z.extent≤j) (h : j<z.extent+v.length) :
      view (branch p b f) (Needle.due i.val (z.extent+v.length)) j=
      view (run (row p q)) (Needle.due i.val (z.extent+v.length)) j := by
    rw [c] at h ⊢
    have m := maskEq p b f i j l h
    rw [boundary]
    exact m
  rw [←a]
  change Needle.advance (program p) (view (branch p b f)) _ z=_
  simp only [Needle.advance,e]
  rw [Needle.pack_eq _ _ g]

theorem trajectory (p b f : Bool) (i : Fin 6) :
    observer (branch p b f) i.val=stamp p b f i.val := by
  obtain ⟨i,l⟩ := i
  dsimp only
  induction i with
  | zero => cases p <;> cases b <;> rfl
  | succ i ih =>
    change Needle.advance (program (mode (branch p b f))) _ i (observer (branch p b f) i)=_
    rw [ih (by omega),retainedMode]
    exact advance p b f ⟨i,by omega⟩

theorem head (p b f : Bool) (i : Fin 6) :
    view (branch p b f) (observer (branch p b f) i.val).date i.val=
      (tape p (route b f i.val) i.val).head?.getD false := by
  rw [trajectory,stamp]
  exact (headEq p b f i).trans (physical p _ i)

theorem write (p b f : Bool) (i : Fin 5) :
    let z := observer (branch p b f) i.val
    let y := observer (branch p b f) (i.val+1)
    let t := Needle.due i.val y.extent
    z.date<t ∧ t<y.date ∧ ∀j,z.extent≤j → j<y.extent →
      view (branch p b f) t j=key p (route b f i.val) false j := by
  dsimp only
  rw [trajectory p b f ⟨i.val,by omega⟩,trajectory p b f ⟨i.val+1,by omega⟩]
  refine ⟨?_,?_,?_⟩
  · rw [boundary];exact (order p _ i).1
  · rw [boundary];exact (order p _ i).2
  intro j l h
  have e := maskEq p b f i j l h
  rw [boundary] at h ⊢
  exact e.trans (receipt p _ i j h)

end Rule30.Penta.Switch
