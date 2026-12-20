import Rule30.Cascade

/-!
Two cells with an eventually periodic time trace force an eventually
periodic initial row to their west. It suffices to keep the three cases
00, 01 and 1*. No restriction is placed on the eastern continuation.
-/
namespace Rule30.LampStop.Borrow.Periodic
set_option Elab.async false

def mark (a b : Bool) : Nat := a.toNat+(a || b).toNat
def column (x : Row) (j : Int) (t : Nat) := mark (run x t j) (run x t (j+1))
def Repeats (s : Nat → Nat) (n p : Nat) := ∀t, n≤t → s (t+p)=s t

variable {x : Row} {i j : Int} {t n p : Nat} {s r : Nat → Nat}

theorem high (a b : Bool) : (mark a b==2)=a := by cases a <;> cases b <;> rfl
theorem anyHigh (a b : Bool) : (mark a b != 0)=(a || b) := by cases a <;> cases b <;> rfl
theorem bound (x : Row) (j : Int) (t : Nat) : column x j t<3 := by
  rw [column,mark]
  cases run x t j <;> cases run x t (j+1) <;> decide

theorem recover (x : Row) (j : Int) (t : Nat) :
    column x (j-1) t=
    mark ((column x j (t+1)==2) ^^ (column x j t != 0)) (column x j t==2) := by
  simp only [column,high,anyHigh,Int.sub_add_cancel]
  rw [run,step,localRule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem left (h : Repeats (column x j) n p) (d : Nat) :
    Repeats (column x (j-↑d)) n p := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    intro t g
    rw [show j-↑(d+1)=j-↑d-1 by omega,recover,recover x _ t,
      show t+p+1=t+1+p by omega,ih _ g,ih _ (by omega)]

def save (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 3*save s n+s n

theorem size (s : Nat → Nat) (h : ∀i,s i<3) (n : Nat) : save s n<3^n := by
  induction n with
  | zero => simp [save]
  | succ n ih => rw [save,Nat.pow_succ];have := h n;omega

theorem extract (a : ∀i,s i<3) (b : ∀i,r i<3) (h : save s n=save r n)
    (t : Nat) (l : t<n) : s t=r t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [save,save] at h
    have := a n
    have := b n
    by_cases e : t=n
    · subst t;omega
    exact ih (by omega) (by omega)

theorem same (f : Repeats (column x i) n p) (g : Repeats (column x j) n p)
    (l : 0<p) (e : save (column x i) (n+p)=save (column x j) (n+p)) :
    column x i=column x j := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : t<n+p
    · exact extract (bound _ _) (bound _ _) e t a
    rw [←Nat.sub_add_cancel (show p≤t by omega),f _ (by omega),g _ (by omega),ih _ (by omega)]

theorem extend (h : column x i=column x j) (d : Nat) :
    column x (i-↑d)=column x (j-↑d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    funext t
    rw [show i-↑(d+1)=i-↑d-1 by omega,show j-↑(d+1)=j-↑d-1 by omega,
      recover,recover x (j-↑d),ih]

theorem whole (l : 0<p) (h : Repeats (column x j) n p) :
    ∃a q : Nat,0<q ∧ a+q≤3^(n+p) ∧
      ∀i : Int,i≤j-↑a → ∀t, run x t (i-↑q)=run x t i := by
  have b (d : Nat) : save (column x (j-↑d)) (n+p)<3^(n+p) := size _ (bound _ _) _
  obtain ⟨u,v,e,r,f⟩ := Cascade.duplicate _ _ b
  have m := same (left h u) (left h v) l f
  refine ⟨u,v-u,by omega,by omega,?_⟩
  intro i a t
  have g := congrFun (extend m (j-↑u-i).toNat) t
  rw [show j-↑u-↑(j-↑u-i).toNat=i by omega,
    show j-↑v-↑(j-↑u-i).toNat=i-↑(v-u:Nat) by omega] at g
  simpa only [column,high] using congrArg (fun z => z==2) g.symm

theorem west (l : 0<p) (h : ∀t,n≤t → ∀i : Int,j≤i → i≤j+1 → run x (t+p) i=run x t i) :
    ∃a q : Nat,0<q ∧ a+q≤3^(n+p) ∧ ∀i : Int,i≤j-↑a → x (i-↑q)=x i := by
  have b : Repeats (column x j) n p := by
    intro t e
    rw [column,column,h _ e j (by omega) (by omega),h _ e (j+1) (by omega) (by omega)]
  obtain ⟨a,q,c,d,g⟩ := whole l b
  exact ⟨a,q,c,d,fun i e => g i e 0⟩

end Rule30.LampStop.Borrow.Periodic
