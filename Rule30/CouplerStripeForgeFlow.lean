import Rule30.CouplerStripeForgeStart

/-! The left pattern moves east two sites in two ticks, while
the single-seed field is written westward. Their first contact has
a direct one-bit report from the start of the flight. -/
namespace Rule30.WriteChain.Forge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

private theorem moves (b : Nat) (j : Int) : run (empty b) 2 j=empty b (j-2) := by
  by_cases w : j≤0
  · have g : ∀i≤(2:Int)*↑(0:Nat),empty b i=stripe i := fun _ l => if_pos (by omega)
    rw [show run (empty b) 2 j=step (step (empty b)) j by rfl,
      Duplex.advance (Duplex.advance g) _ (by omega),empty,if_pos (by omega),
      ←alternating.two (j-2),Int.sub_add_cancel]
  by_cases e : 3<j
  · have g := Duplex.shifted (x:=empty b) (y:=fun _ => false) (d:=0)
      (a:=2) (b:=j+2) (fun i l _ => by
        rw [empty,if_neg (by omega),if_neg (by omega)]) 2 j (by omega) (by omega)
    rw [Int.zero_add] at g
    rw [g,empty,if_neg (by omega),if_neg (by omega)]
    rfl
  rcases show j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl <;>
    simp only [run,step,empty] <;> cases digit b <;> rfl

theorem drift (b t : Nat) (l : t%2=0) (j : Int) :
    run (empty b) t j=empty b (j-↑t) := by
  suffices g : ∀k : Nat,∀i : Int,run (empty b) (2*k) i=empty b (i-↑(2*k:Nat)) by
    have e := g (t/2) j
    rwa [show 2*(t/2)=t by omega] at e
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih =>
    intro i
    have p : run (empty b) 2=shift (empty b) (-2) := by
      funext r
      rw [moves,shift,show (-2:Int)+r=r-2 by omega]
    rw [Nat.mul_succ,Nat.add_comm,run_add,p,shifted,shift,ih]
    congr 1
    omega

variable {x : Row} {n a b : Nat}

theorem Seed.flight (h : Seed x n a b) (t : Nat) (j : Int)
    (l : 1+↑(b%2:Nat)+2*↑t≤↑(origin (delay n a b))+j) (r : j≤limit n) :
    run x t (↑(origin (delay n a b))-↑t+j)=ray (ray Counter.one (seedAge a)) t j := by
  let p := origin (delay n a b)
  have g := Duplex.shifted (a:=1+↑(b%2:Nat)-↑p)
    (d:=(p:Int)) (b:=(limit n:Int)) (y:=ray Counter.one (seedAge a))
    (fun j u v => h.pulse j (by dsimp [p] at u;omega) v) t (j-↑t)
    (by dsimp [p];omega) (by omega)
  rw [show (↑(origin (delay n a b)):Int)-↑t+j=↑p+(j-↑t) by dsimp [p];omega,g]
  rfl

def grown (x : Row) (n a : Nat) := shift (run x (charge n a)) (charge n a)

theorem Seed.loaded (h : Seed x n a b) : Loaded (grown x n a) n a b := by
  have c := charged n a
  have z := position n a b
  have w (j : Int) (l : j≤1) : grown x n a j=empty b j := by
    rw [Forge.grown,shift,h.western.after _ _ (by unfold origin at z ⊢;omega),
      drift _ _ (by omega),show (↑(charge n a):Int)+j-↑(charge n a)=j by omega]
  refine ⟨fun j l => (w j (by omega)).trans (if_pos l),w 1 (by decide),?_⟩
  intro j l r
  rw [Forge.grown,shift,show (↑(charge n a):Int)+(↑(origin b)+j)=
    ↑(origin (delay n a b))-↑(charge n a)+j by omega,h.flight _ _ (by omega) r,
    create _ _ _ r]

theorem Seed.triggered (h : Seed x n a b) : First x (delay n a b) := by
  have g := h.loaded.triggered.1
  rw [trigger,grown,shifted,shift,←run_add,
    show (↑(charge n a):Int)+(↑b+4)=↑(delay n a b)+4 by unfold delay;omega] at g
  refine ⟨g,?_⟩
  intro t l
  let j : Int := 2*↑t+4-↑(origin (delay n a b))
  have e : j<0 := by unfold j origin;omega
  have p := h.flight t j (by dsimp [j];omega) (by omega)
  rw [←Carrier.add,(Counter.root.after _).blank _ e,
    show (↑(origin (delay n a b)):Int)-↑t+j=↑t+4 by dsimp [j];omega] at p
  exact p

end Rule30.WriteChain.Forge
