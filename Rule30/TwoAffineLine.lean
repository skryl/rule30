import Rule30.TwoMachine

/-! A finite test for unbounded counter relations. Work along
one positive input axis at a time. One step of the machine stays
affine when the input registers have constant zero predicates. -/
namespace Rule30.Two.Affine
set_option Elab.async false

def Line (f : Nat → Nat) := ∃ s, ∀ n, f n=f 0+s*n
def Fixed (f : Nat → Nat) := ∀ n, f n=0 ↔ f 0=0
structure Regular (f : Nat → Nat) : Prop where
  line : Line f
  fixed : Fixed f

variable {f g : Nat → Nat}

theorem Line.same (h : Line f) (k : Line g) (a : f 0=g 0) (b : f 1=g 1) (n : Nat) :
    f n=g n := by
  obtain ⟨s,e⟩ := h
  obtain ⟨t,d⟩ := k
  have eq : s=t := by
    have u := e 1
    have v := d 1
    rw [Nat.mul_one] at u v
    omega
  rw [e n,d n,a,eq]

theorem Line.constant (a : Nat) : Line (fun _ => a) := ⟨0,by simp⟩
theorem Line.plus (h : Line f) (k : Line g) : Line (fun n => f n+g n) := by
  obtain ⟨s,e⟩ := h
  obtain ⟨t,d⟩ := k
  refine ⟨s+t,fun n => ?_⟩
  dsimp
  rw [e n,d n,Nat.add_mul]
  omega

theorem Line.mul (h : Line f) (a : Nat) : Line (fun n => a*f n) := by
  obtain ⟨s,e⟩ := h
  exact ⟨a*s,fun n => by dsimp;rw [e n,Nat.mul_add,Nat.mul_assoc]⟩

theorem Line.pred (h : Line f) (a : f 0≠0) : Line (fun n => f n-1) := by
  obtain ⟨s,e⟩ := h
  exact ⟨s,fun n => by dsimp;rw [e n];omega⟩

theorem Regular.constant (a : Nat) : Regular (fun _ => a) :=
  ⟨Line.constant a,fun _ => Iff.rfl⟩

theorem Regular.positive : Regular Nat.succ :=
  ⟨⟨1,by intro n;simp;omega⟩,by intro n;simp⟩

theorem Regular.plus (h : Regular f) (k : Regular g) :
    Regular (fun n => f n+g n) := by
  refine ⟨h.line.plus k.line,?_⟩
  intro n
  simp only [Nat.add_eq_zero_iff,h.fixed n,k.fixed n]

theorem Regular.mul (h : Regular f) (a : Nat) : Regular (fun n => a*f n) := by
  refine ⟨h.line.mul a,?_⟩
  intro n
  simp only [Nat.mul_eq_zero,h.fixed n]

variable {Q : Type} {c z : Nat → Config Q}

structure Family (c : Nat → Config Q) : Prop where
  pc : ∀ i, (c i).pc=(c 0).pc
  x : Line (fun i => (c i).x)
  y : Line (fun i => (c i).y)

theorem Family.same (h : Family c) (k : Family z) (a : c 0=z 0) (b : c 1=z 1)
    (n : Nat) : c n=z n := by
  have p := (h.pc n).trans ((congrArg Config.pc a).trans (k.pc n).symm)
  have x : (c n).x=(z n).x := h.x.same k.x (congrArg Config.x a) (congrArg Config.x b) n
  have y : (c n).y=(z n).y := h.y.same k.y (congrArg Config.y a) (congrArg Config.y b) n
  exact (show ∀ r s : Config Q, r.pc=s.pc → r.x=s.x → r.y=s.y → r=s by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl;rfl) _ _ p x y

end Rule30.Two.Affine
