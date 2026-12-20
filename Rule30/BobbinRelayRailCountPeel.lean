import Rule30.BobbinRelayRailCountForce

/-! Transfer the finite check to arbitrary cuts of an actual orbit.
Losing the first three and last two trits suffices to move back two
rays while preserving the phase index used for the shorter band. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1000000

def Band (x : Tape) (n p l : Nat) := ∀ i<l, state (passes x i) n=phase (p+i)

variable {x : Tape} {n p l k : Nat}

theorem Band.here (h : Band x n p l) (a : 0<l) : state x n=phase p := h 0 a

theorem Band.move (h : Band x n p l) (a : k<l) :
    Band (scan x) n (p+1) k := by
  intro j u
  have b := h (1+j) (by omega)
  rw [passes_add] at b
  rw [Nat.add_assoc];exact b

theorem Band.skip (h : Band x n p l) (a b : Nat) (u : a+b≤l) :
    Band (passes x a) n (p+a) b := by
  intro i v
  rw [←passes_add,Nat.add_assoc,h _ (by omega)]

theorem possibility (h : Band x (n+4) p l) : possible p (four x n) l=true := by
  induction l generalizing p x with
  | zero => rfl
  | succ l ih =>
    rw [possible,List.any_eq_true]
    refine ⟨state x n,letter _,?_⟩
    rw [endAt,h.here (by omega),moves,ih (h.move (by omega))]
    simp

theorem actual {m : Carry} (h : Band x (n+4) p (k+3))
    (a : forced m p (four x n) k=true) : state (passes x k) (n+2)=m := by
  induction k generalizing p x with
  | zero =>
    rw [forced,List.all_eq_true] at a
    have t := a (state x n) (letter _)
    rw [endAt,if_pos (h.here (by omega)),mid,moves,
      possibility (h.move (show 2<0+3 by omega))] at t
    simpa [passes] using t
  | succ k ih =>
    rw [forced,List.all_eq_true] at a
    have t := a (state x n) (letter _)
    rw [endAt,if_pos (h.here (by omega)),moves] at t
    rw [show k+1=1+k by omega,passes_add]
    exact ih (h.move (by omega)) t

theorem localRule (h : Band x (n+4) p 6) : state (passes x 3) (n+2)=phase p :=
  actual (k:=3) h (checked _ _)

theorem peel (h : Band x (n+4) p l) (a : k+5≤l) :
    Band (passes x 3) (n+2) p k := by
  intro i u
  have r := localRule (h.skip i 6 (by omega))
  rw [←passes_add,show 3+i=i+3 by omega,passes_add]
  exact r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
