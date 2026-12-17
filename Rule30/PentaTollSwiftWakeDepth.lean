import Rule30.PentaTollSwiftWakeSwitchInstall

/-!
A test for the period of the moving cell that crosses a stationary
operation. Two readings of its ray disagree at a delay divisible by
2^n. All of the first n moving digits agree at these two dates.
The ray through the station therefore lies at or beyond level n.
These comparisons certify the raw bit used by the station. No phase
information from the comparison is supplied to the operation.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
open Transit.Front (Rays)
set_option Elab.async false
set_option maxHeartbeats 1800000

def ray (j : Int) (t : Nat) := j-↑t
def Period (x : Row) (a : Int) (d : Nat) :=
  ∀ v,Ruler.frame x (v+d) a=Ruler.frame x v a

def Cross (x : Row) (j : Int) (t n : Nat) :=
  ∃ u m : Nat,t=u+2^n*m ∧ Ruler.frame x u (ray j t)≠run x t j

variable {x : Row} {j : Int} {t n : Nat} {r : Nat → Int}

theorem here (x : Row) (j : Int) (t : Nat) :
    Ruler.frame x t (ray j t)=run x t j := by
  rw [Ruler.frame,ray,Int.sub_add_cancel]

theorem Period.multiple {d : Nat} (h : Period x j d) (m : Nat) : Period x j (d*m) := by
  intro t
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem Cross.excludes (h : Cross x j t n) {d : Nat} (l : d ∣ 2^n) :
    ¬Period x (ray j t) d := by
  intro g
  obtain ⟨u,m,e,b⟩ := h
  obtain ⟨k,f⟩ := l
  apply b
  rw [←here x j t]
  have a := g.multiple (k*m) u
  rw [←Nat.mul_assoc,←f,←e] at a
  exact a.symm

theorem Cross.high (h : Cross x j t n) (v : Rays x 1 r) :
    ray j t≤r n ∧ ∃ u,u<t ∧ Ruler.frame x u (ray j t)≠run x t j ∧
      ∀ k,k<n → Ruler.frame x u (r k)=Ruler.frame x t (r k) := by
  obtain ⟨u,m,e,b⟩ := h
  have a (i : Int) (l : r n<i) : Ruler.frame x u i=Ruler.frame x t i := by
    have z := v.right n u m l
    rw [Nat.one_mul,←e] at z
    exact z.symm
  have c : u≠t := by
    intro g
    rw [g,here] at b
    exact b rfl
  refine ⟨Int.le_of_not_gt (fun l => b ((a _ l).trans (here x j t))),
    u,by omega,b,fun k l => a _ (v.earlier l)⟩

theorem Cross.dyadic (h : Cross x j t n) (v : Rays x 1 r) :
    (∀ k,k≤n → ¬Period x (ray j t) (2^k)) ∧
    ∃ k,n<k ∧ Period x (ray j t) (2^k) := by
  have b (k : Nat) (l : k≤n) := h.excludes (Nat.pow_dvd_pow 2 l)
  refine ⟨b,?_⟩
  let k := (r 0-ray j t).toNat+1
  have e : r k<ray j t := by have := v.upper k;unfold k at *;omega
  have a : Period x (ray j t) (2^k) := by
    intro s
    have f := (v.shift k s).2 _ e
    rwa [Nat.one_mul] at f
  exact ⟨k,Nat.lt_of_not_ge (fun l => b _ l a),a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Depth
