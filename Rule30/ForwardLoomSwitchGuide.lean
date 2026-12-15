import Rule30.ForwardLoomSwitchOp

/-! A controller for the remaining operations is pulled back on
an unperturbed plate. It never uses the current state or its higher
continuation. A cleared cut suffices for the composition law. -/
namespace Rule30.ForwardLoom.Switch
open Rotor.Front.Pair.Compass.Queue.Flare
open Quick.Seven.Library.Steer.Back (predecessor forward)

def fuse (a : Int) (z x : Row) : Row := fun i => if i<a then z i else x i

def Upper (a : Int) (z : Row) := ∀ i≥a, z i=plate a 0 i

def guide (a : Int) (z : Row) : Nat → Row
  | 0 => z
  | u+1 => predecessor (plate a (u+1)) (guide a z u) (a-↑u-1)

theorem rotate (a : Int) (u : Nat) : step (plate a (u+1))=plate a u := by
  funext i
  rw [step,plate,plate,plate,plate,
    show 124-39*↑(u+1:Nat)+(i-1-a)=124-39*↑(u+1:Nat)+(i-a)-1 by omega,
    show 124-39*↑(u+1:Nat)+(i+1-a)=124-39*↑(u+1:Nat)+(i-a)+1 by omega,
    tick,show 124-39*↑(u+1:Nat)+(i-a)+39=124-39*↑u+(i-a) by omega]

variable {x z : Row} {a : Int} {u : Nat}

theorem Upper.common (g : Upper a z) (u : Nat) (i : Int) (e : a-↑u≤i) :
    guide a z u i=plate a u i := by
  cases u with
  | zero => exact g _ (by omega)
  | succ u => rw [guide,predecessor,if_pos (by omega)]

theorem Upper.step (g : Upper a z) (u : Nat) : Rule30.step (guide a z (u+1))=guide a z u := by
  rw [guide]
  apply forward
  rw [rotate]
  exact fun i e => g.common _ _ (by omega)

theorem Upper.join (g : Upper a z) (h : ∀ i≤a, x i=plate a (u+1) i) :
    Rule30.step (fuse (a-↑(u+1:Nat)) (guide a z (u+1)) x)=
      fuse (a-↑u) (guide a z u) (Rule30.step x) := by
  have p (i : Int) (hi : i≤a) :
      fuse (a-↑(u+1:Nat)) (guide a z (u+1)) x i=guide a z (u+1) i := by
    rw [fuse]
    split
    · rfl
    rw [h i hi,g.common _ _ (by omega)]
  funext i
  change _=if i<a-↑u then _ else _
  split
  · rename_i hi
    rw [←g.step u,Rule30.step,Rule30.step,p _ (by omega),p _ (by omega),p _ (by omega)]
  rw [Rule30.step,Rule30.step,fuse,fuse,fuse,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem install (g : Upper a z) (h : Clear x a u) :
    run (fuse (a-↑u) (guide a z u) x) u=fuse a z (run x u) := by
  induction u generalizing x with
  | zero => simp only [run,guide,Int.natCast_zero,Int.sub_zero]
  | succ u ih =>
    have p : ∀ i≤a, x i=plate a (u+1) i := fun i hi => h 0 (by omega) _ hi
    have q : Clear (step x) a u := by
      intro s hs i hi
      have b := h (s+1) (by omega) _ hi
      rw [show u+1-(s+1)=u-s by omega,Nat.add_comm s 1,run_add] at b
      exact b
    rw [Nat.add_comm u 1,run_add,run_add]
    change run (step (fuse (a-↑(1+u:Nat)) (guide a z (1+u)) x)) u=fuse a z (run (step x) u)
    rw [Nat.add_comm 1 u,g.join p]
    exact ih q

end Rule30.ForwardLoom.Switch
