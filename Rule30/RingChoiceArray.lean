import Rule30.RingChoicePrint

/-!
A program consists of independently installed address fields and
blank holds. Each program prefix has a physical output on a separate
ray. Nothing after the current field enters its answer. The prefix
beyond the last field holds the most recent message indefinitely.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3500000
noncomputable section

variable {k : Nat}

abbrev Task (k : Nat) := Option (Address k)

def cell : Task k → Tape
  | none => dark
  | some u => fun j => if j<fence (level k) then guard (level k) j
      else decide (j=stamp u)

def Latest (c : Nat → Task k) (j i : Nat) (u : Address k) :=
  j≤i ∧ c j=some u ∧ ∀ m,j<m → m≤i → c m=none

namespace Port
variable (g : Port single k)

def scale := head k+g.site+1
def pitch := stride (12*k)*g.scale
def place (i : Nat) := g.pitch*i
def port (i : Nat) := g.place i+head k+g.site
def array (c : Nat → Task k) : Tape := fun r => cell (c (r/g.pitch)) (r%g.pitch)
def read (x : Row) (i d : Nat) := (g.schedule d).map (signal x (g.port i))

theorem space : head k+g.site<g.pitch :=
  Nat.le_mul_of_pos_left g.scale (show 0<stride (12*k) from
    Nat.mul_pos (by decide) (Nat.two_pow_pos _))

theorem room (i : Nat) : g.place i≤g.port i ∧ g.port i<g.place (i+1) := by
  have p := g.space
  unfold port place
  rw [Nat.mul_succ]
  omega

theorem physical_cell (c : Nat → Task k) (i m : Nat) (l : m<g.pitch) :
    g.array c (g.place i+m)=cell (c i) m := by
  have p := g.space
  rw [array,place,Nat.mul_add_div (by omega),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.add_comm (g.pitch*i),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem finite (c : Nat → Task k) (r : Nat) (h : ∀ i≥r,c i=none) :
    ∀ m≥g.place r,g.array c m=false := by
  intro m l
  have p := g.space
  have q : r≤m/g.pitch := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm];exact l)
  rw [array,h _ q]
  rfl

theorem mark {c : Nat → Task k} {i j : Nat} {u : Address k} (a : Latest c j i u) :
    Mark (g.array c) (g.place j) u (g.port i) := by
  obtain ⟨l,s,d⟩ := a
  obtain ⟨h₁,h₂⟩ := g.room i
  have t := g.space
  have z := (legal u).1
  have y := (legal u).2
  constructor
  · intro m v
    rw [g.physical_cell _ _ _ (by omega),s];simp only [cell,if_pos v]
  intro r p q
  by_cases b : r<g.place (j+1)
  · have b' : g.place (j+1)=g.place j+g.pitch := Nat.mul_succ _ _
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show g.place j≤r by omega)
    rw [e,g.physical_cell _ _ _ (by omega),s]
    simp only [cell,if_neg (show ¬m<fence (level k) by omega)]
    exact decide_eq_decide.mpr (by omega)
  have v : j+1≤r/g.pitch := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm];exact Nat.le_of_not_lt b)
  have w : r/g.pitch<i+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (by rw [Nat.mul_comm];exact Nat.lt_of_le_of_lt q h₂)
  have b' : g.place (j+1)=g.place j+g.pitch := Nat.mul_succ _ _
  rw [array,d _ v (by omega),decide_eq_false (by omega)]
  rfl

theorem link {i j : Nat} (h : j≤i) :
    g.port i=g.out (g.place j) (g.scale*(i-j)) := by
  have a := Nat.mul_sub g.pitch i j
  have b := Nat.mul_le_mul_left g.pitch h
  unfold port out location place
  rw [← Nat.mul_assoc,←pitch,a]
  omega

theorem answer {c : Nat → Task k} {i j d : Nat} {u : Address k} (a : Latest c j i u)
    (l : g.port i<d) (e : level k≤d) :
    g.read (row (g.array c)) i d=g.message u := by
  have q := g.mark a
  rw [read]
  rw [g.link a.1] at q l ⊢
  exact g.decode q l e

end Port
end
end Rule30.RingChoice
