import Rule30.FlareForestFix

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

/-- A guard zone computed from the program and tape width only. -/
def volume (p : Program) (is : List (Phase p)) :=
  (is.map fun i => (p.rules i).length).sum
def scale (p : Program) : Nat → Nat
  | 0 => 1
  | n+1 => 1+volume p (indices p)*scale p n
def allot (p : Program) (n : Nat) := n*scale p p.size

variable {p : Program} {i : Phase p} {a n e : Nat} {w : Word}

theorem ruleLe {is : List (Phase p)} (h : i∈is) : (p.rules i).length≤volume p is := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rw [List.mem_cons] at h
    rcases h with rfl|v
    · simp [volume]
    have := ih v
    unfold volume at *
    rw [List.map_cons,List.sum_cons];omega

theorem emitLe (p : Program) (a : Nat) (w : Word) :
    (emit p a w).length≤w.length*volume p (indices p) := by
  induction w generalizing a with
  | nil => simp [emit]
  | cons b w ih =>
    have g := ih (a+1)
    have z := ruleLe (member p (phase p a))
    rw [emit,List.length_append,List.length_cons,Nat.succ_mul]
    cases b <;> simp <;> omega

theorem enough (p : Program) (n : Nat) : n≤allot p n := by
  have z : 1≤scale p p.size := by
    cases p.size with
    | zero => exact Nat.le_refl 1
    | succ n => rw [scale];omega
  simpa using Nat.mul_le_mul_left n z

theorem noChild (z : sees p a (layer p e 0) w=false) : emit p a w=[] := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [emit,if_neg (by decide),ih (a:=a+1) (by simpa [sees] using z)]
      rfl
    simp [sees,layer] at z

theorem endPhase (l : Aligned p) (h : (a+w.length)%p.size=e%p.size) :
    (a+w.length+(emit p a w).length)%p.size=e%p.size := by
  rw [Nat.add_mod,onGrid l,h];simp

theorem expires (l : Aligned p) (h : (a+w.length)%p.size=e%p.size)
    (z : sees p a (layer p e n) w=false) :
    ∃ t≤w.length*scale p n, halted (rows p a w t) := by
  induction n generalizing a w with
  | zero =>
    refine ⟨w.length,by simp [scale],?_⟩
    rw [pass,noChild z]
    rfl
  | succ n ih =>
    rw [layer,←across l] at z
    obtain ⟨t,u,b⟩ := ih (endPhase l h) (by rw [samePhase h];exact z)
    refine ⟨w.length+t,?_,by rw [thenRows];exact b⟩
    have g := Nat.mul_le_mul_right (scale p n) (emitLe p a w)
    rw [scale,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
    omega

theorem survives (l : Aligned p) (h : (a+w.length)%p.size=e%p.size)
    (z : sees p a (lasting p e) w=true) (t : Nat) :
    ¬halted (rows p a w t) := by
  induction t using Nat.strongRecOn generalizing a w with
  | ind t ih =>
    by_cases b : t<w.length
    · exact prior p a b
    have v : 0<w.length := by cases w <;> simp_all [sees]
    have q : sees p (a+w.length) (lasting p e) (emit p a w)=true := by
      rw [samePhase h,across l,stable];exact z
    have g := ih (t-w.length) (by omega) (endPhase l h) q
    rw [←thenRows,Nat.add_sub_of_le (by omega)] at g
    exact g

def persistent (p : Program) (w : Word) := sees p 0 (lasting p w.length) w

theorem classification (l : Aligned p) (w : Word) :
    Halts next halted (initial p w) ↔ persistent p w=false := by
  rw [←zero,Halts]
  constructor
  · rintro ⟨t,g⟩
    cases h : persistent p w
    · rfl
    exact False.elim (survives (a:=0) (w:=w) (e:=w.length) l (by simp) h t g)
  intro h
  obtain ⟨t,_,b⟩ := expires (a:=0) (w:=w) (e:=w.length) (n:=p.size) l (by simp) h
  exact ⟨t,b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
