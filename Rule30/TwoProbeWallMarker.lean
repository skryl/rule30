import Rule30.TwoProbeWall

/-!
An autonomous medium realizing the comparison experiment. A single particle
carries a finite phase and follows a straight staircase. The sensors see
presence only. Nothing in this medium can react to them.
-/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

abbrev Phase := Fin 370290
abbrev Cell := Option Phase

def phase (t : Nat) : Phase := ⟨(173058*t)%370290,Nat.mod_lt _ (by decide)⟩
def pace (r : Phase) : Phase := ⟨(r.val+173058)%370290,Nat.mod_lt _ (by decide)⟩
def west (r : Phase) : Bool := decide (370290 ≤ r.val+173058)

def localRule (here east : Cell) : Cell :=
  match here,east with
  | some r,_ => if west r then none else some (pace r)
  | none,some r => if west r then some (pace r) else none
  | none,none => none

def single (n t : Nat) (i : Int) : Cell :=
  if i=marker n t then some (phase t) else none

def evolve (n : Nat) : Nat → Int → Cell
  | 0 => single n 0
  | t+1 => fun i => localRule (evolve n t i) (evolve n t (i+1))

theorem clock (t : Nat) : phase (t+1)=pace (phase t) := by
  apply Fin.ext
  simp only [phase,pace]
  omega

theorem shift (n t : Nat) :
    marker n (t+1) = if west (phase t) then marker n t-1 else marker n t := by
  simp only [west,phase,marker,decide_eq_true_eq]
  split <;> omega

theorem particle (n t : Nat) (i : Int) :
    evolve n t i=single n t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [evolve,ih]
    simp only [single,shift,clock]
    by_cases h : i=marker n t
    · have e : i+1 ≠ marker n t := by omega
      have u : i ≠ marker n t-1 := by omega
      cases g : west (phase t) <;> simp [localRule,h,g,e]
      rw [if_neg (by omega)]
    by_cases e : i+1=marker n t
    · have u : i=marker n t-1 := by omega
      cases g : west (phase t) <;> simp only [if_neg h,if_pos e,localRule,g] <;> simp [h,u]
      rw [if_neg (by omega)]
    have u : i ≠ marker n t-1 := by omega
    cases g : west (phase t) <;> simp [localRule,h,g,e,u]

theorem bit (n t : Nat) (i : Int) : (evolve n t i).isSome = field n t i := by
  rw [particle,single,field]
  split <;> simp_all

end Rule30.Two.ProbeWall
