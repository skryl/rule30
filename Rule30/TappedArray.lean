import Rule30.TappedPhysical

namespace Rule30.Ruler.Tapped

/-- A two-register assignment, low bits first. -/
structure Data where
  a : Bool
  b : Bool
  d : Bool
  z : Bool

def Found (e : Engine) (i t : Nat) (c : Code) (p : Bool) (v : Data) :=
  Interface e i t c p ∧ X e i c (frame e.x t)=num v.a v.d ∧
    Y e i c (frame e.x t)=num v.b v.z

variable (e : Engine) (i t : Nat)

theorem Interface.later {c : Code} {p : Bool} (h : Interface e i t c p) (k : Nat) :
    Interface e i (atStep e i t k) c p := by
  intro n
  have a := h (k+n)
  have b (m : Nat) : row e i (atStep e i t k) m = row e i t (k+m) := by
    simp [row,atStep,Nat.mul_add,Nat.add_assoc]
  dsimp only at a ⊢
  rw [b,b,← Nat.add_assoc]; exact a

theorem Interface.transport {c : Code} {p : Bool} {s : Nat}
    (h : Interface e i t c p)
    (eq : ∀ j ≥ e.fromSite (i+3), frame e.x s j=frame e.x t j) :
    Interface e i s c p := by
  have a := order e (a:=i) (b:=i+3) (by omega)
  have b := order e (a:=i+1) (b:=i+3) (by omega)
  have d := order e (a:=i+2) (b:=i+3) (by omega)
  intro k
  dsimp only [X,Y,row,atStep]
  rw [add e.x s,add e.x s]
  simp only [same eq _ _ (Int.le_of_lt a),same eq _ _ (Int.le_of_lt b),
    same eq _ _ (Int.le_of_lt d),same eq _ _ (Int.le_refl _)]
  rw [← add,← add]
  exact h k

theorem Found.transport {c : Code} {p : Bool} {s : Nat} {v : Data}
    (h : Found e i t c p v)
    (eq : ∀ j ≥ e.fromSite (i+3), frame e.x s j=frame e.x t j) :
    Found e i s c p v := by
  have a := order e (a:=i) (b:=i+3) (by omega)
  have b := order e (a:=i+1) (b:=i+3) (by omega)
  have d := order e (a:=i+2) (b:=i+3) (by omega)
  refine ⟨Interface.transport _ _ _ h.1 eq,?_⟩
  unfold X Y
  rw [eq _ (Int.le_of_lt a),eq _ (Int.le_of_lt b),eq _ (Int.le_of_lt d),
    eq _ (Int.le_refl _)]
  exact h.2

/-- Pick the code and branch polarity before the data is specified. -/
theorem select :
    ∃ c p, ∀ v : Data, ∃ k < 16, Found e i (atStep e i t k) c p v := by
  obtain ⟨r,lt,g⟩ := calibrate e i t
  let s := atStep e i t r
  let q := wires e i s
  let c := q.code
  let p := change q.z 0
  refine ⟨c,p,fun v => ?_⟩
  obtain ⟨k,b,a,l,d,z⟩ := q.full v.a v.b v.d v.z
  have code := Interface.later _ _ _ (controller e i s g) k
  have ok : Found e i (atStep e i t (r+k)) c p v := by
    have eq : atStep e i t (r+k)=atStep e i s k := by
      unfold s atStep;simp [Nat.mul_add,Nat.add_assoc]
    rw [eq]
    refine ⟨code,?_,?_⟩
    · change q.X k=num _ _
      rw [Tracks.X,a,d]
    change q.Y k=num _ _
    rw [Tracks.Y,l,z]
  by_cases sm : r+k<16
  · exact ⟨r+k,sm,ok⟩
  refine ⟨r+k-16,by omega,Found.transport _ _ _ ok ?_⟩
  have r16 := row16 e i t (r+k-16)
  rw [show r+k-16+16=r+k by omega] at r16
  exact fun j hj => (r16 j hj).symm

theorem weight (n : Nat) : e.spacing (4*n) = e.spacing 0*16^n := by
  simp only [Engine.spacing,Nat.pow_zero,Nat.mul_one,Nat.pow_mul,Nat.mul_assoc]

/-- On the unchanged orbit, any number of disjoint four-tap banks can
display arbitrary prescribed pairs simultaneously. Their controllers
are all in operation from the same instant onward. -/
theorem array (N : Nat) (v : Nat → Data) :
    ∃ k < 16^N, ∀ j < N, ∃ c p, Found e (4*j) (atStep e 0 t k) c p (v j) := by
  induction N with
  | zero => exact ⟨0,by decide,fun j h => by omega⟩
  | succ n ih =>
    obtain ⟨k,lt,prev⟩ := ih
    obtain ⟨c,p,all⟩ := select e (4*n) (atStep e 0 t k)
    obtain ⟨m,small,h⟩ := all (v n)
    refine ⟨k+16^n*m,?_,?_⟩
    · have a := Nat.mul_le_mul_left (16^n) (show m+1≤16 by omega)
      rw [Nat.mul_succ] at a
      rw [Nat.pow_succ];omega
    have eq : atStep e 0 t (k+16^n*m)=atStep e (4*n) (atStep e 0 t k) m := by
      simp [atStep,weight,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    intro j hj
    rw [eq]
    by_cases same : j=n
    · rw [same];exact ⟨c,p,h⟩
    obtain ⟨a,b,ok⟩ := prev j (by omega)
    refine ⟨a,b,Found.transport _ _ _ ok ?_⟩
    have low := order e (a:=4*j+3) (b:=4*n) (by omega)
    intro l hl
    rw [atStep,Nat.add_comm]
    exact e.intact (4*n) m _ l (by change l>e.fromSite (4*n);omega)

end Rule30.Ruler.Tapped
