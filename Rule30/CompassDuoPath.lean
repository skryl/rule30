import Rule30.CompassDuoSite

/-!
A path certificate records every straight leg and checks every
ordinary tick including the shared endpoints. Permuting the three
roles costs no time. The alarm is invariant under those permutations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (denominator)

def Bank.swap (a : Bank) : Bank := ⟨a.y,a.x,a.z⟩
def Bank.flip (a : Bank) : Bank := ⟨a.x,a.z,a.y⟩
def Bank.turn (a : Bank) : Bank := ⟨a.z,a.x,a.y⟩

inductive Path (d : Nat) : Bank → Nat → Bank → Prop
  | leg {a t b} (v : Bank) : speed d v → (∀ k, k≤t → safe d (shift a v k)) →
      shift a v t=b → Path d a t b
  | thenDo {a t b u c} : Path d a t b → Path d b u c → Path d a (t+u) c
  | swap {a t b} : Path d a t b → Path d a t b.swap
  | flip {a t b} : Path d a t b → Path d a t b.flip
  | turn {a t b} : Path d a t b → Path d a t b.turn

variable {d t u : Nat} {a b c v : Bank}

theorem symmetric (d : Nat) (a : Bank) :
    (twice d a.swap ↔ twice d a) ∧ (twice d a.flip ↔ twice d a) ∧
    (twice d a.turn ↔ twice d a) := by
  simp [twice,Bank.swap,Bank.flip,Bank.turn,and_comm,or_assoc,or_comm,or_left_comm]

theorem shifted (d : Nat) (a v : Bank) (h : speed d v) (t : Nat) :
    let r := shift a v t
    let s := shift a v (t+1);
    (-1≤site d s.x-site d r.x ∧ site d s.x-site d r.x≤1) ∧
    (-1≤site d s.y-site d r.y ∧ site d s.y-site d r.y≤1) ∧
    (-1≤site d s.z-site d r.z ∧ site d s.z-site d r.z≤1) := by
  obtain ⟨i,j,k,l,m,n⟩ := h
  have f := move i j (a.x+v.x*t)
  have g := move k l (a.y+v.y*t)
  have r := move m n (a.z+v.z*t)
  simp only [shift,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,←Int.add_assoc]
  exact ⟨⟨f.1,f.2.1⟩,⟨g.1,g.2.1⟩,r.1,r.2.1⟩

theorem Path.ends (f : Path d a t b) : ¬twice d a ∧ ¬twice d b := by
  induction f with
  | leg v _ q h =>
    subst_vars
    exact ⟨quiet (by simpa [shift] using q 0 (Nat.zero_le _)),quiet (q _ (Nat.le_refl _))⟩
  | thenDo _ _ i j => exact ⟨i.1,j.2⟩
  | swap _ i => exact ⟨i.1,mt (symmetric ..).1.mp i.2⟩
  | flip _ i => exact ⟨i.1,mt (symmetric ..).2.1.mp i.2⟩
  | turn _ i => exact ⟨i.1,mt (symmetric ..).2.2.mp i.2⟩

theorem Path.trans (h : Path d a t b) (g : Path d b u c) {n : Nat} (e : t+u=n) :
    Path d a n c := e ▸ h.thenDo g

theorem still (t : Nat) (h : safe d a) : Path d a t a := by
  have := range d
  refine .leg ⟨0,0,0⟩ (by simp only [speed];omega) ?_ ?_
  · intro k _
    simpa [shift] using h
  simp [shift]

theorem normal (v : Bank) (a₁ : -512≤v.x) (a₂ : v.x≤4606)
    (b₁ : -512≤v.y) (b₂ : v.y≤4606) (c₁ : -512≤v.z) (c₂ : v.z≤4606) :
    speed d v := by
  have := range d
  unfold speed
  omega

end Rule30.Rotor.Front.Pair.Compass.Duo
