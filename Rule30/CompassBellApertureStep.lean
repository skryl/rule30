import Rule30.CompassBellApertureWall

/-!
A high left input turns Rule 30 into NOR. At the next tick the
left input is low, so the gate result can change it. The test of
two consecutive zeros uses only one stationary site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

def Aligned (T t : Nat) (x : Row) := ∀ n : Nat, x (-1-↑n)=wall T t n

def Hit (x : Row) := x 0=false ∧ x 1=false

def Heard (x : Row) (t : Nat) := run x t (-1)=false ∧ run x (t+1) (-1)=false

variable {T t : Nat} {x : Row}

theorem Aligned.read (h : Aligned T t x) : x (-1)=lamp T t := h 0

theorem Aligned.advance (h : Aligned T t x) (a : t<T) (low : t=1 → x 0=false) :
    Aligned T (t+1) (step x) := by
  intro n
  rw [step,show -1-(↑n:Int)-1 = -1-↑(n+1:Nat) by omega,h,h,←inverse]
  cases n with
  | zero =>
    change localRule _ (lamp T t) (x 0)=localRule _ (lamp T t) false
    by_cases e : t=1
    · rw [low e]
    simp [localRule,lamp,Nat.mod_eq_of_lt a,e]
  | succ n =>
    rw [show -1-(↑(n+1:Nat):Int)+1 = -1-↑n by omega,h]
    rfl

theorem Aligned.high (h : Aligned T 0 x) : x (-1)=true := by simp [h.read,lamp]

theorem Aligned.gate (h : Aligned T 0 x) : step x 0=true ↔ Hit x := by
  change localRule (x (-1)) (x 0) (x 1)=true ↔ _
  rw [h.high]
  simp [localRule,Hit]

theorem Aligned.first (h : Aligned T 0 x) (p : 3≤T) : Aligned T 1 (step x) :=
  h.advance (by omega) (by omega)

theorem Aligned.low (h : Aligned T 0 x) (p : 3≤T) : step x (-1)=false := by
  simp [(h.first p).read,lamp,Nat.mod_eq_of_lt (show 1<T by omega)]

theorem Aligned.heard (h : Aligned T 0 x) (p : 3≤T) : Heard x 1 ↔ Hit x := by
  have e : step x (-2)=true := by
    have a := (h.first p) 1
    change step x (-2)=localRule (lamp T 2) (lamp T 1) false at a
    simp [lamp,localRule,Nat.mod_eq_of_lt (show 1<T by omega),
      Nat.mod_eq_of_lt (show 2<T by omega)] at a
    exact a
  change step x (-1)=false ∧ localRule (step x (-2)) (step x (-1)) (step x 0)=false ↔ _
  rw [e,h.low p,←h.gate]
  simp [localRule]

theorem Aligned.early (h : Aligned T 0 x) : ¬Heard x 0 := by
  simp [Heard,run,h.high]

theorem Aligned.follows (h : Aligned T 0 x) (_p : 3≤T) (off : ¬Hit x)
    (u : Nat) (a : u≤T) : Aligned T u (run x u) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    apply (ih (by omega)).advance (by omega)
    rintro rfl
    exact Bool.eq_false_iff.mpr (fun q => off (h.gate.mp q))

theorem Aligned.reset (h : Aligned T 0 x) (p : 3≤T) (off : ¬Hit x) :
    Aligned T 0 (run x T) := by
  intro n
  rw [h.follows p off T (by omega),restored T n (by omega)]

theorem Aligned.quiet (h : Aligned T 0 x) (p : 3≤T) (off : ¬Hit x)
    (u : Nat) (a : u<T) : ¬Heard x u := by
  intro g
  have l := ((h.follows p off u (by omega)).read.symm.trans g.1)
  have r := ((h.follows p off (u+1) (by omega)).read.symm.trans g.2)
  simp [lamp,Nat.mod_eq_of_lt a] at l
  rw [l] at r
  simp [lamp,Nat.mod_eq_of_lt (show 2<T by omega)] at r

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
