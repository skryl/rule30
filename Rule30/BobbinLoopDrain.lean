import Rule30.BobbinLoopStart

/-!
The extra zero shifts the position of every older Y on the next
visit. The ensuing X train feeds the phase-three singleton rule
one last time for every record, including the newest one.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word line)
open Orbit (At Sends bank steady)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable (r : Nat) {x : Word} {t : Nat}

theorem clear (h : At x t 4 (test r true)) :
    At x (t+10*r+21) 0 (bank (r+1) (X++[false])) ∧
    At x (t+15*r+32) 1 (copies X (r+1)++Y) ∧
    At x (t+20*r+42) 1 (copies X (r+1)++[false]) ∧
    At x (t+25*r+48) 2 (copies X (r+1)) ∧
    At x (t+30*r+53) 2 (zeros (r+1)) := by
  have a := read r _ h
  have b := a.pass ((steady (r+1)).join
    (show Sends 4 0 (extra true++Z) (X++[false]) from ⟨rfl,rfl⟩))
  rw [next,bank,show t+first r+(copies Y (r+1)++(extra true++Z)).length=t+10*r+21 by
    simp [first,copies.length,extra,Y,Z];omega] at b
  have c := b.pass (((show Sends 0 0 Y X from ⟨rfl,rfl⟩).copies (r+1)).join
    (show Sends 0 1 (X++[false]) Y from ⟨rfl,rfl⟩))
  rw [show t+10*r+21+(copies Y (r+1)++(X++[false])).length=t+15*r+32 by
    simp [copies.length,Y,X];omega] at c
  have same := (show Sends 1 1 X X from ⟨rfl,rfl⟩).copies (r+1)
  have d := c.pass (same.join (show Sends 1 1 Y [false] from ⟨rfl,rfl⟩))
  rw [show t+15*r+32+(copies X (r+1)++Y).length=t+20*r+42 by
    simp [copies.length,Y,X];omega] at d
  have e := d.pass (same.join (show Sends 1 2 [false] [] from ⟨rfl,rfl⟩))
  rw [show t+20*r+42+(copies X (r+1)++[false]).length=t+25*r+48 by
    simp [copies.length,X];omega,List.append_nil] at e
  have f := e.pass ((show Sends 2 2 X [false] from ⟨rfl,rfl⟩).copies (r+1))
  rw [show t+25*r+48+(copies X (r+1)).length=t+30*r+53 by
    simp [copies.length,X];omega] at f
  exact ⟨b,c,d,e,f⟩

theorem exhausts (h : At x t 4 (test r true)) (k : Nat) :
    line source x k=[] ↔ t+cost r≤k := by
  have z := (clear r h).2.2.2.2.2
  have g := Orbit.lows _ z (r+1) (by omega)
  have a := Orbit.lows _ z r (by omega)
  have e : t+30*r+53+r+1=t+cost r := by unfold cost;omega
  constructor
  · intro f
    apply Decidable.byContradiction
    intro b
    have q := Bobbin.blank x k (t+30*r+53+r-k) f
    rw [Nat.add_sub_of_le (by omega),a,show r+1-r=1 by omega] at q
    cases q
  intro l
  rw [Nat.sub_self,←Nat.add_assoc,e] at g
  have b := Bobbin.blank x _ (k-(t+cost r)) g
  rwa [Nat.add_sub_of_le l] at b

end Rule30.ForwardLoom.Bobbin.Loop
