import Rule30.PentaPostWire

/-! Finite preparations that agree at the station for a long
interval but give different answers just east of it. At the
beginning of the interval we can place the westernmost high of
the eastern segment at any chosen positive address. -/
namespace Rule30.Penta.Post
set_option Elab.async false
namespace Echo

def mask (D : Nat) (q : Signal) : Signal :=
  fun d => if d<D then polarity q d D else false

def target (D j : Nat) : Signal := fun d => decide (d+j=D)
def tape (D j : Nat) := wire (mask D) (target D j)
def row (D j : Nat) := patch (tape D j) (2*D+1)
def history (D j : Nat) := trace (row D j)

variable {D j d t : Nat}

theorem causal_mask (D : Nat) : Prior (mask D) := by
  intro q q' d e
  rw [mask,mask,causal e]

theorem clear (D j : Nat) : Clear (row D j) := patch_clear _ _
theorem bounded (D j : Nat) : Bounded (row D j) := patch_small ..

theorem decoded (e : d≤2*D) :
    (history D j d ^^ mask D (history D j) d)=target D j d :=
  partial_dispatch (causal_mask D) _ _ _ (by omega)

theorem dark (a : 0<j) (l : D≤d) (u : d≤2*D) : history D j d=false := by
  have f := decoded (j:=j) u
  rw [mask,if_neg (by omega),target,decide_eq_false (by omega),Bool.xor_false] at f
  exact f

theorem place (j : Nat) (i : Int) (l : 0<i) (u : i≤D) :
    run (row D j) D i = decide (i=↑j) := by
  let n := D-i.toNat
  have e : n<D := by unfold n;omega
  have f := decoded (j:=j) (d:=n) (D:=D) (by omega)
  rw [mask,if_pos e,←read,history,exact (clear D j),target,
    show (D:Int)-n=i by unfold n;omega] at f
  rw [f]
  exact decide_eq_decide.mpr (by unfold n;omega)

theorem frontier (u : j≤D) (a : t<j) (i : Int) (l : 0≤i) (h : i+t≤j) :
    run (row D j) (D+t) i=decide (i+t=j) := by
  induction t generalizing i with
  | zero =>
    by_cases k : i=0
    · subst i
      rw [decide_eq_false (by omega)]
      exact dark a (by omega) (by omega)
    simpa using place (D:=D) j i (by omega) (by omega)
  | succ t ih =>
    by_cases k : i=0
    · subst i
      rw [decide_eq_false (by omega)]
      exact dark (D:=D) (j:=j) (d:=D+(t+1)) (by omega) (by omega) (by omega)
    rw [←Nat.add_assoc,run,step,localRule,ih (by omega) (i-1) (by omega) (by omega),
      ih (by omega) i (by omega) (by omega),ih (by omega) (i+1) (by omega) (by omega),
      decide_eq_false (by omega : i-1+t≠(j:Int)),decide_eq_false (by omega : i+t≠(j:Int)),
      Bool.false_or,Bool.false_xor]
    exact decide_eq_decide.mpr (by omega)

end Echo
end Rule30.Penta.Post
