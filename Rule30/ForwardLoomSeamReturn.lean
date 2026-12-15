import Rule30.ForwardLoomSeamStrip

/-! Repeated translated returns on a finite stationary band.
The displacement may be smaller than the period, or even zero. -/
namespace Rule30.ForwardLoom.Strip

def Stock (x : Row) (a : Int) (d n p c : Nat) :=
  ∀j≤n,∀i,a≤i → i<a+2*↑d →
    run x (j*d+p) (i+c)=run x (j*d) i

variable {x : Row} {a : Int} {d n p c : Nat}

def moved (x : Row) (p c : Nat) : Row := fun i => run x p (i+c)

theorem moved_run (x : Row) (p c t : Nat) (i : Int) :
    run (moved x p c) t i=run x (t+p) (i+c) := by
  induction t generalizing i with
  | zero => simp [run,moved]
  | succ t ih =>
    rw [Nat.succ_add,run,run,step,step,ih,ih,ih]
    congr 2 <;> omega

theorem Stock.agree (h : Stock x a d n p c) : Repeated x (moved x p c) a d n := by
  intro j e i l u
  rw [moved_run,h _ e _ l u]

theorem Stock.back (h : Stock x a d n p c) (g : 0<d) (v : c≤p)
    (j r : Nat) (i : Int) (e : j*p+r≤n*d) (l : a+↑(j*p+r : Nat)≤i+↑(n*d : Nat))
    (u : i≤a+↑d) :
    run x (j*p+r) i=run x r (i-↑(j*c:Nat)) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at e l
    have z := h.agree.now g (j*p+r) (by omega) (i-c) (by omega) (by omega)
    rw [moved_run,show i-↑c+↑c=i by omega] at z
    have b := ih (i-c) (by omega) (by omega) (by omega)
    rw [Nat.succ_mul,Nat.succ_mul,show j*p+p+r=j*p+r+p by omega,←z,b]
    congr 1
    omega

end Rule30.ForwardLoom.Strip
