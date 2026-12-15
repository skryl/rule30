import Rule30.ForwardBounceClock

/-!
A command opens one front unit after a delayed launch. Shifting
the installed tape by sixteen rear units leaves room for the
initial two-bell alignment. Appending one letter multiplies the
rear unit by eight, independently of all the remaining letters.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (launch limit body)
open Pulse (Word)

def level (n : Nat) (w : Word) := limit (3*n) w
def scale (n : Nat) (w : Word) := 2^(level n w)
def stage (n : Nat) (w : Word) := launch (3*n) w+2^(3*n)
def base (n : Nat) (w : Word) := 16*scale n w+launch (3*n) w
def date (n : Nat) (w : Word) := base n w+2^(3*n)

theorem level_pop (n : Nat) (b : Bool) (w : Word) :
    level n (b::w)=level (n+1) w := by
  rw [level,level,Queue.consLimit,Nat.mul_succ]

theorem stage_range (n : Nat) (w : Word) :
    0<stage n w ∧ stage n w≤2*scale n w := by
  have k := Queue.range (3*n) w
  have z := Nat.two_pow_pos (3*n)
  have a : 2^(3*n)≤2^(level n w) :=
    Nat.pow_le_pow_right (by decide) (by unfold level limit;omega)
  simp only [scale,stage,level] at *
  omega

theorem date_stage (n : Nat) (w : Word) :
    date n w=16*scale n w+stage n w := by
  rw [date,base,stage,Nat.add_assoc]

theorem stage_first (w : Word) : stage 0 w=launch 0 w+1 := rfl

theorem stage_put (n : Nat) (w : Word) (b : Bool) :
    stage n (w++[b])=stage n w+Digit b (scale n w) := by
  rw [stage,stage,Queue.added,body,body]
  cases b <;> simp [Digit,Bool.toNat,scale,level] <;> omega

theorem level_put (n : Nat) (w : Word) (b : Bool) :
    level n (w++[b])=level n w+3 := by
  simp [level,limit] <;> omega

theorem scale_put (n : Nat) (w : Word) (b : Bool) :
    scale n (w++[b])=8*scale n w := by
  rw [scale,scale,level_put,Nat.pow_add,show 2^3=8 from rfl,Nat.mul_comm]

inductive Pump (B : Bells) : Word → Nat → Nat → Prop
  | done {t} : Pump B [] t t
  | put {t u r b v} : Write B b t u → Pump B v u r → Pump B (b::v) t r

variable {B : Bells} {O i n t u r : Nat} {w v : Word}

theorem Pump.unique (h : Pump B v t u) (g : Pump B v t r) : u=r := by
  induction h generalizing r with
  | done => cases g;rfl
  | put h _ ih =>
    cases g with
    | put a g =>
      obtain rfl := h.unique a
      exact ih g

theorem pump (h : Schedule B O (2^i)) (k : i≤level n w) (d : O+t=date n w)
    (v : Word) : ∃ u, Pump B v t u ∧ O+u=date n (w++v) ∧ i≤level n (w++v) := by
  induction v generalizing t w with
  | nil =>
    rw [List.append_nil]
    exact ⟨_,.done,d,k⟩
  | cons b v ih =>
    have e : scale n w=2^i*2^(level n w-i) := by
      rw [scale,←Nat.pow_add,Nat.add_sub_of_le k]
    rw [date_stage] at d
    obtain ⟨a,m,f⟩ := write h e d (stage_range ..).1 (stage_range ..).2 b
    have s : O+a=date n (w++[b]) := by
      rw [date_stage,scale_put,stage_put];omega
    obtain ⟨u,g,j,y⟩ := ih (by rw [level_put];omega) s
    rw [List.append_assoc] at j y
    exact ⟨u,.put m g,j,y⟩

theorem align (h : Schedule B (launch 0 w) (scale 0 w)) :
    ∃ t, Align B 1 t ∧ launch 0 w+t=date 0 w := by
  obtain ⟨t,a,e⟩ := sync h (stage_first w).symm (stage_range ..).1 (stage_range ..).2
  rw [date_stage]
  exact ⟨t,a,e⟩

end Rule30.ForwardBounce
