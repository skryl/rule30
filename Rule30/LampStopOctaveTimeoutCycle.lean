import Rule30.HiddenFollowPhaseBridge

/-!
A limit of fixed-width delay readers on the phase-34 protocol.
Each extra cell of an idle western interval can at most double the
return period of the interval. Even the raw eastern clock pairs can
vary between histories, provided their effective pairs agree.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Phase
open Ruler (frame)

def period (n : Nat) := 34*2^n

def Interval (x y : Row) (j : Int) (n : Nat) :=
  ∀i,j-↑n≤i → i<j → x i=y i

def Force (x : Row) (i : Int) := x (i+1) || x (i+2)

variable {x y : Row} {j : Int} {p q t n : Nat}

theorem period_mod (n : Nat) : period n%34=0 := by
  unfold period
  omega

theorem period_succ (n : Nat) : period (n+1)=period n+period n := by
  unfold period
  rw [Nat.pow_succ]
  omega

private theorem next (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i=(frame x t i ^^ Force (frame x t) i) := by
  rw [Ruler.add]
  generalize frame x t = z
  simp only [frame,run,step,localRule,Int.natCast_one,Force,
    show i+1-1=i by omega,show i+1+1=i+2 by omega]

theorem input (u : Border x j p) (v : Border y j q) (e : p%34=q%34) :
    x j=y j ∧ (x j || x (j+1))=(y j || y (j+1)) := by
  obtain ⟨a,c,f⟩ := u.small
  obtain ⟨b,d,g⟩ := v.small
  rw [show pair p=pair q by rw [pair,pair,e],←g] at f
  have i := c 0 (by decide)
  have k := d 0 (by decide)
  have l := c 1 (by decide)
  have m := d 1 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at i k l m
  rw [i,k,l,m]
  exact (by decide : ∀ a b : Fin 4, eff a.val=eff b.val →
    a.val.testBit 0=b.val.testBit 0 ∧
    (a.val.testBit 0 || a.val.testBit 1)=(b.val.testBit 0 || b.val.testBit 1)) a b f

theorem Interval.force (h : Interval x y j n) (u : Border x j p) (v : Border y j q)
    (e : p%34=q%34) (i : Int) (l : j-↑n-1≤i) (r : i<j) :
    Force x i=Force y i := by
  have z := input u v e
  unfold Force
  by_cases a : i+1=j
  · rw [a,show i+2=j+1 by omega]
    exact z.2
  rw [h (i+1) (by omega) (by omega)]
  by_cases b : i+2=j
  · rw [b,z.1]
  rw [h (i+2) (by omega) (by omega)]

theorem Interval.parallel (h : Interval x y j n)
    (u : ∀r,r<t → Border (frame x r) j (p+r))
    (v : ∀r,r<t → Border (frame y r) j (q+r)) (e : p%34=q%34) :
    Interval (frame x t) (frame y t) j n ∧
    (frame x t (j-↑n-1) ^^ frame y t (j-↑n-1))=(x (j-↑n-1) ^^ y (j-↑n-1)) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact ⟨h,rfl⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (fun r l => u r (by omega)) (fun r l => v r (by omega))
    have z := a.force (u t (by omega)) (v t (by omega)) (by omega)
    constructor
    · intro i l r
      rw [next,next,z i (by omega) r,a i l r]
    rw [next,next,z _ (by omega) (by omega),←b]
    exact (by decide : ∀a b c : Bool,((a ^^ c) ^^ (b ^^ c))=(a ^^ b)) _ _ _

theorem returns (h : ∀r,r<period n → Border (frame x r) j (p+r)) :
    ∀i,j-↑n≤i → i<j → frame x (period n) i=x i := by
  induction n with
  | zero => intro i l r;omega
  | succ n ih =>
    rw [period_succ] at h ⊢
    have u : ∀r,r<period n → Border (frame x r) j (p+r) :=
      fun r l => h r (by omega)
    have v : ∀r,r<period n → Border (frame (frame x (period n)) r) j (p+period n+r) := by
      intro r l
      rw [←Ruler.add,Nat.add_assoc]
      exact h _ (by omega)
    have a : Interval (frame x (period n)) x j n := ih u
    obtain ⟨b,c⟩ := a.parallel v u (by have := period_mod n;omega)
    rw [Ruler.add]
    intro i l r
    by_cases s : j-↑n≤i
    · exact (b i s r).trans (a i s r)
    rw [show i=j-↑n-1 by omega]
    exact (by decide : ∀d e f : Bool,(d ^^ e)=(e ^^ f) → d=f) _ _ _ c

theorem shift (h : ∀r,r<t+period n → Border (frame x r) j (p+r)) :
    ∀i,j-↑n≤i → i<j → frame x (t+period n) i=frame x t i := by
  rw [Ruler.add]
  apply returns (p:=p+t)
  intro r l
  rw [←Ruler.add,Nat.add_assoc]
  exact h _ (by omega)

end Rule30.LampStop.Octave.Timeout
