import Rule30.CompassBellCrestTempoFieldCarryAltoWall

/-! Pull the terminal periodic wall back through the whole computation with a linear width bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def atWest (x : Row) (n : Nat) := x (-8723-↑n)
def Base (x : Row) (t : Nat) :=
  ∀n,1+52*t≤n → atWest x n=Mast.west (backPhase t) n

variable {x : Row} {t n : Nat} {a : Bool}

theorem left (x : Row) (n : Nat) :
    atWest x (n+2)=(atWest (Rule30.step x) (n+1) ^^ (atWest x (n+1) || atWest x n)) := by
  unfold atWest Rule30.step localRule
  rw [show -8723-↑(n+1:Nat)-1= -8723-↑(n+2:Nat) by omega,
    show -8723-↑(n+1:Nat)+1= -8723-↑n by omega]
  simp

theorem pair (v u : Nat → Bool) (n : Nat) (a : 1≤n)
    (h : ∀i,n≤i+1 → v (i+2)=(u (i+1) ^^ (v (i+1) || v i)))
    (c : u n=false) (b : u (n+1)=true) (d : u (n+2)=false) :
    v (n+3)=true ∧ v (n+4)=(!u (n+3)) := by
  have q := h (n-1) (by omega)
  rw [show n-1+1=n by omega,show n-1+2=n+1 by omega,c] at q
  rw [h (n+2) (by omega),h (n+1) (by omega),h n (by omega),q,b,d]
  cases v n <;> cases v (n-1) <;> simp

theorem previous (h : Base (Rule30.step x) t) : Base x (t+1) := by
  obtain ⟨l,g,q,v,z⟩ := reset t
  let k := key t
  let u := Mast.west (backPhase t)
  let w := Mast.west (backPhase (t+1))
  have r (i : Nat) (p : k≤i+1) :
      atWest x (i+2)=(u (i+1) ^^ (atWest x (i+1) || atWest x i)) := by
    rw [left,h _ (Nat.le_trans l p)]
  have s (i : Nat) (_ : k≤i+1) : w (i+2)=(u (i+1) ^^ (w (i+1) || w i)) := by
    unfold u w
    rw [prior _ _ (by unfold backPhase;omega),
      show (backPhase (t+1)+1)%14=backPhase t by unfold backPhase;omega]
  have e := pair _ _ k (by unfold k;omega) r q v z
  have f := pair _ _ k (by unfold k;omega) s q v z
  have same (j : Nat) : atWest x (k+3+j)=w (k+3+j) ∧ atWest x (k+4+j)=w (k+4+j) := by
    induction j with
    | zero => exact ⟨e.1.trans f.1.symm,e.2.trans f.2.symm⟩
    | succ j ih =>
      rw [show k+3+(j+1)=k+4+j by omega,show k+4+(j+1)=k+3+j+2 by omega,
        r _ (by omega),s _ (by omega),show k+3+j+1=k+4+j by omega,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  intro n p
  have y := (same (n-(k+3))).1
  rwa [show k+3+(n-(k+3))=n by unfold k;omega] at y

theorem reverse (h : Base (run x t) n) : Base x (n+t) := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [show n+(t+1)=n+1+t by omega]
    exact ih (previous h)

theorem rewind (h : Entry (view (run x t) (-8722)) a) : Base x t := by
  rw [←Nat.zero_add t]
  apply reverse
  intro i _
  have q := h.1 i
  rw [view,show -8722+(-1-↑i)= -8723-↑i by omega] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
