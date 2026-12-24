import Rule30.CouplerStripeAbacusCycle

/-! The contact is the first high on the same ray in every
experiment. Both parities of the unary operand use the same
two-cell transfer after that first high. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def trigger (x : Row) (t : Nat) := run x t (↑t+4)
def First (x : Row) (t : Nat) := trigger x t=true ∧ ∀u<t,trigger x u=false

variable {x : Row} {n a b : Nat}

private theorem blank (h : Loaded x n a b) (j : Int)
    (l : 1+↑(b%2:Nat)≤j) (r : j<origin b) : x j=false := by
  have g := h.incoming (j-↑(origin b)) (by omega) (by omega)
  rw [show (↑(origin b):Int)+(j-↑(origin b))=j by omega,phase,
    (Counter.root.after _).blank _ (by omega)] at g
  exact g

private theorem launchWest (h : Loaded x n a b) :
    ∀j≤(2:Int)*↑(b%2:Nat),run x (b%2) j=stripe j := by
  rcases show b%2=0 ∨ b%2=1 by omega with l|l
  · rw [l]
    exact h.west
  rw [l]
  intro j r
  by_cases u : j≤0
  · exact Duplex.advance (i:=0) h.west _ u
  have z := h.parity
  rw [digit,l] at z
  have o := h.west 0 (by decide)
  have p := blank h 2 (by omega) (by unfold origin;omega)
  have q := blank h 3 (by omega) (by unfold origin;omega)
  rcases show j=1 ∨ j=2 by omega with rfl|rfl
  · change localRule (x 0) (x 1) (x 2)=_
    rw [o,z,p]
    rfl
  change localRule (x 1) (x 2) (x 3)=_
  rw [z,p,q]
  rfl

theorem Loaded.launch (h : Loaded x n a b) :
    Duplex.Fuel (run x (b%2)) (b%2) (b/2) (true,digit (a+b)) := by
  refine ⟨launchWest h,?_⟩
  intro j l r
  have k : Duplex.point (b%2) (b/2) (true,digit (a+b))=
      ↑(origin b)-↑(b%2:Nat) := by
    simp only [Duplex.point,Duplex.startAt,if_pos,origin]
    omega
  rw [k] at r ⊢
  have q := h.flight (b%2) (j-(↑(origin b)-↑(b%2:Nat))) (by omega)
    (by have := bounds n;omega)
  rw [show (↑(origin b):Int)-↑(b%2:Nat)+(j-(↑(origin b)-↑(b%2:Nat)))=j by omega,
    leading _ _ _ (by omega),show digit (a+b%2)=digit (a+b) by
      exact congrArg (fun k : Nat => decide (k=1)) (show (a+b%2)%2=(a+b)%2 by omega)] at q
  exact q

theorem Loaded.arrival (h : Loaded x n a b) :
    Duplex.Ready (run x b) (head b) (true,digit (a+b)) := by
  have f := h.launch.later (Nat.le_refl _)
  rw [←run_add,Nat.sub_self,show b%2+2*(b/2)=b by omega,
    show b%2+b/2=head b by unfold head;omega] at f
  exact f.received

private theorem silent {i m : Nat} {s : Duplex.Bits} (h : Duplex.Fuel x i (m+1) s) :
    x (2*↑i+3)=false ∧ step x (2*↑i+4)=false := by
  have l := Duplex.point.bounds i (m+1) s
  have z (j : Int) (a : 2*↑i<j) (b : j≤2*↑i+5) := h.zero j a (by omega)
  rw [step,z _ (by omega) (by omega),z _ (by omega) (by omega),
    z _ (by omega) (by omega),z _ (by omega) (by omega)]
  exact ⟨rfl,rfl⟩

theorem Loaded.triggered (h : Loaded x n a b) : First x b := by
  constructor
  · rw [trigger]
    rcases show (↑b:Int)+4=2*↑(head b)+3 ∨ (↑b:Int)+4=2*↑(head b)+4 by
        unfold head;omega with e|e
    · rw [e];exact h.arrival.1.2.2.2.1
    rw [e];exact h.arrival.1.2.2.2.2
  intro u l
  rw [trigger]
  by_cases g : b%2=0
  · have z := h.launch.silent u (by omega)
    rw [←run_add,g,Nat.zero_add,show (2:Int)*↑(0:Nat)+4+↑u=↑u+4 by omega] at z
    exact z
  by_cases p : u=0
  · rw [p]
    exact blank h _ (by omega) (by unfold origin;omega)
  let k := (u-1)/2
  have m : k<b/2 := by dsimp [k];omega
  have z := h.launch.later (Nat.le_of_lt m)
  rw [show b/2-k=b/2-k-1+1 by omega,←run_add] at z
  rcases show u=b%2+2*k ∨ u=b%2+2*k+1 by dsimp [k];omega with e|e
  · rw [e,show (↑(b%2+2*k:Nat):Int)+4=2*↑(b%2+k:Nat)+3 by omega]
    exact (silent z).1
  rw [e,show (↑(b%2+2*k+1:Nat):Int)+4=2*↑(b%2+k:Nat)+4 by omega]
  exact (silent z).2

end Rule30.WriteChain.Abacus
