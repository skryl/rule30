import Rule30.PentaPostSlice

/-! Echo witnesses using actual input literals for any one fixed
cyclic tag header. The interfering high and the identical dark
continuations fit strictly inside the payload interval. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
variable (c : CTS.Program) {n d t D j k m : Nat}

def pulse (n D j : Nat) := input c n (Echo.mask D) (Echo.target D j)
def light (n D j : Nat) := seed c (pulse c n D j)

theorem extent (n D j : Nat) : (pulse c n D j).length=n := length ..

theorem dark (n : Nat) (p : 0<j) (a : start c n≤D) (b : D≤d) (u : d<stop c n) :
    trace (light c n D j) d=false := by
  have y := controls c (Echo.causal_mask D) (Echo.target D j) (Nat.le_trans a b) u
  dsimp only at y
  rw [Echo.mask,if_neg (by omega),Echo.target,decide_eq_false (by omega),Bool.xor_false] at y
  exact y

theorem place (n : Nat) (l : start c n+j≤D) (u : D<stop c n)
    (i : Int) (a : 0<i) (b : i≤j) :
    run (light c n D j) D i=decide (i=↑j) := by
  let d := D-i.toNat
  have e : d<D := by unfold d;omega
  have y := controls c (Echo.causal_mask D) (Echo.target D j)
    (d:=d) (n:=n) (by unfold d;omega) (by omega)
  dsimp only at y
  rw [Echo.mask,if_pos e,←read,exact (clear c _),Echo.target,
    show (D:Int)-d=i by unfold d;omega] at y
  unfold light pulse
  rw [y]
  exact decide_eq_decide.mpr (by unfold d;omega)

theorem arrive (n : Nat) (w : start c n+j≤D) (u : D+t<stop c n)
    (a : t<j) (i : Int) (l : 0≤i) (h : i+t≤j) :
    run (light c n D j) (D+t) i=decide (i+t=j) := by
  induction t generalizing i with
  | zero =>
    by_cases b : i=0
    · subst i
      rw [decide_eq_false (by omega)]
      exact dark c n a (by omega) (by omega) u
    simpa using place c n w u i (by omega) (by omega)
  | succ t ih =>
    by_cases b : i=0
    · subst i
      rw [decide_eq_false (by omega)]
      exact dark c n (j:=j) (D:=D) (by omega) (by omega) (by omega) u
    rw [←Nat.add_assoc,run,step,localRule,ih (by omega) (by omega) (i-1) (by omega) (by omega),
      ih (by omega) (by omega) i (by omega) (by omega),
      ih (by omega) (by omega) (i+1) (by omega) (by omega),
      decide_eq_false (by omega : i-1+t≠(j:Int)),decide_eq_false (by omega : i+t≠(j:Int)),
      Bool.false_or,Bool.false_xor]
    exact decide_eq_decide.mpr (by omega)

theorem clash (p : 0<k) (cut : Nat) (code : List Bool → Nat → Nat)
    (b : ∀x d,code x d<m) :
    ∃x y D d, x.length=y.length ∧ cut≤D ∧ D≤d ∧
      start c x.length≤D ∧ d<stop c x.length ∧
      code x D=code y D ∧ Agree (seed c x) (seed c y) D d ∧
      run (seed c x) (d+k) ↑k ≠ run (seed c y) (d+k) ↑k := by
  let n := cut+3*k+2*m+1
  let D := start c n+2*k+m
  let z (i : Nat) := pulse c n D (2*k+i)
  obtain ⟨i,j,r,s,e⟩ := Cascade.duplicate m (fun i => code (z i) D) (fun _ => b _ _)
  have a : start c n+(2*k+j)≤D := by unfold D;omega
  have f : cut≤D := by unfold D start n;omega
  have u : D+(i+k)<stop c n := by unfold D stop n;omega
  have size (i : Nat) : (z i).length=n := extent ..
  refine ⟨z i,z j,D,D+i,by rw [size,size],f,by omega,by rw [size];omega,by rw [size];omega,e,?_,?_⟩
  · intro d l v
    exact (dark c n (j:=2*k+i) (by omega) (by omega) l (by omega)).trans
      (dark c n (j:=2*k+j) (by omega) (by omega) l (by omega)).symm
  change run (light c n D (2*k+i)) (D+i+k) k≠run (light c n D (2*k+j)) (D+i+k) k
  rw [Nat.add_assoc,arrive c n (j:=2*k+i) (by omega) u (by omega) _ (by omega) (by omega),
    arrive c n a u (by omega) _ (by omega) (by omega),
    decide_eq_true (by omega),decide_eq_false (by omega)]
  decide

end Rule30.Penta.Post.Literal
