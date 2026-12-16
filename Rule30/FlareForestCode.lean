import Rule30.FlareForestShield

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Mill (point base)
def code (p : Program) : Encoding where
  left := Intercept.left
  right := ⟨[false],by decide⟩
  start _ := 21
  data w := List.ofFn fun i : Fin (endAt p w.length-20).toNat => row p w (21+↑i.val)

variable {p : Program} {w v : Word} {i : Nat} {a : Int}

theorem off (no : ∀ i<w.length,a≠pin p w.length i) :
    row p w a=field p w.length a := by
  have g : wires p w a=false := by
    rw [Bool.eq_false_iff,ne_eq,asking]
    rintro ⟨i,e,_,b⟩
    exact no i e b
  rw [row,g,Bool.or_false]

theorem rightmost (p : Program) (w : Word) :
    Rightmost (row p w) Intercept.Dock.void (endAt p w.length) := by
  constructor
  · rw [off (by intro i h;have := between p h;omega),field,if_neg (by unfold endAt;omega),
      if_neg (by unfold endAt;omega),if_neg (by omega),if_pos rfl]
    change true ≠ false
    decide
  intro a u
  rw [off (by intro i h;have := between p h;omega),field,
    if_neg (by unfold endAt at *;omega),if_neg (by unfold endAt at *;omega),if_pos u]
  rfl

theorem encoded (p : Program) (w : Word) : (code p).row w=row p w := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i l
    rw [off (by intro i h;have := between p h;omega),field,
      if_pos (by unfold last point base;omega),Intercept.board,
      if_neg (by unfold point base;omega)]
    simp only [Intercept.left,Period.read,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,Mill.Socket.bare]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (21:Int)+↑(a-21).toNat=a by omega]
  rename_i g
  rw [List.length_ofFn] at g
  rw [(rightmost p w).2 a (by omega)]
  simp [Period.read,Intercept.Dock.void]

theorem different (p : Program) (h : w.length=v.length) (a : Int) :
    row p w a≠row p v a ↔
      ∃ i<w.length,a=pin p w.length i ∧ digit w i≠digit v i := by
  constructor
  · intro z
    by_cases g : ∃ i<w.length,a=pin p w.length i
    · obtain ⟨i,b,rfl⟩ := g
      refine ⟨i,b,rfl,?_⟩
      rw [literal p b,h,literal p (by omega)] at z
      exact z
    have f : ∀ i<w.length,a≠pin p w.length i :=
      fun i b e => g ⟨i,b,e⟩
    have u := off (w:=w) f
    rw [h] at f u
    exact False.elim (z (u.trans (off (w:=v) f).symm))
  rintro ⟨i,b,rfl,c⟩
  rw [literal p b,h,literal p (by omega)]
  exact c

theorem ordered (p : Program) {m n : Nat} (h : m<n) :
    endAt p m<endAt p n := by
  have z := Nat.mul_le_mul_right (scale p p.size) (Nat.le_of_lt h)
  unfold endAt last point base allot;omega

theorem injective (h : row p w=row p v) : w=v := by
  have e := rightmost p w
  rw [h] at e
  have q := e.unique (rightmost p v)
  have l : w.length=v.length := by
    rcases Nat.lt_trichotomy w.length v.length with b|b|b
    · have := ordered p b;omega
    · exact b
    have := ordered p b;omega
  apply List.ext_getElem l
  intro i a b
  have u := literal p a
  rw [h,l,literal p b] at u
  simpa [digit,List.getElem?_eq_getElem,a,b] using u.symm

/-- Distinct inputs never coalesce, even outside the simulation interval. -/
theorem distinguish (p : Program) (h : w≠v) (t : Nat) :
    run ((code p).row w) t≠run ((code p).row v) t := by
  rw [encoded,encoded]
  apply run_ne_of_bounded (r:=max (endAt p w.length) (endAt p v.length))
    (fun e => h (injective e))
  intro i l
  exact ((rightmost p w).2 i (by omega)).trans ((rightmost p v).2 i (by omega)).symm

theorem extent (p : Program) (w : Word) :
    (code p).left.bits.length=143 ∧ (code p).right.bits.length=1 ∧
    (code p).start w=21 ∧
    ((code p).data w).length=286*allot p w.length+2*w.length+23 := by
  simp only [code,Intercept.left,List.length_ofFn]
  exact ⟨trivial,rfl,trivial,by unfold endAt last point base;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
