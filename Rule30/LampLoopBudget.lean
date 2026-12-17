import Rule30.LampLoopTurns

/-!
Short instructions with a zero command, a one command or a second
short instruction following. A separate rank controls the waiting time
for each property. The local descent checker comes from LampNand.
-/
namespace Rule30.Quick.LampLoop.Pulse

open Packet Plan.Packed
open Seven.Library.Steer.Picket.Vault
open LampNand (read every)
set_option Elab.async false

inductive Request
  | off
  | on
  | again

def bound : Request → Nat
  | .off => 36
  | .on => 32
  | .again => 25

def width : Request → Nat
  | .off | .on => 6
  | .again => 13

def event (k : Request) (x : Nat) : Bool :=
  enable x && !mark x &&
    match k with
    | .off => !Issue.tag x
    | .on => Issue.tag x
    | .again => !mark (Quick.next x)

def validRank (k : Request) (r : Nat) := decide (3 ≤ r ∧ r ≤ 2*bound k+1 ∧ r%2=1)

def start (k : Request) (s : Tree) := decide (∀ i : Fin 8, ∀ j : Fin (2^(width k-3)),
  let x := i.val+8*j.val
  Ready x → event k x=false → every (validRank k) (follow (width k) s x)=true)

variable {x y : Nat} {k : Request}

theorem same (h : Agree x y (width k)) : event k x=event k y := by
  have l : 6≤width k := by cases k <;> decide
  have a : Issue.tag x=Issue.tag y := by
    unfold Issue.tag
    rw [h 0 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega)]
  have e : enable x=enable y := h 0 (by omega)
  unfold event
  rw [e,h.mark (by omega)]
  cases k
  · rw [a]
  · rw [a]
  have p : Agree (Quick.next x) (Quick.next y) 5 := h.sweep
  rw [p.mark (by decide)]

theorem initial {s : Tree} (p : start k s=true) (h : Ready x) (m : event k x=false) :
    3 ≤ rank s (row x) 1 ∧ rank s (row x) 1 ≤ 2*bound k+1 ∧ rank s (row x) 1%2=1 := by
  let y := x % 2^width k
  have z : y < 2^width k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have a : Agree x y (width k) := Agree.truncate x (width k)
  have f : Agree y x (width k) := fun i l => (a i l).symm
  have r : Ready y := f.ready (by cases k <;> decide) h
  have b : event k y=false := (same f).trans m
  have l : y/8 < 2^(width k-3) := by
    cases k <;> simp only [width] at z ⊢ <;> omega
  have v := of_decide_eq_true p ⟨y%8,by omega⟩ ⟨y/8,l⟩
  dsimp only at v
  rw [show y%8+8*(y/8)=y by omega] at v
  have d : Has (row x) 1 (width k) y := fun i hi =>
    ((right 0 x i).trans (a i hi)).symm
  rw [walk _ _ _ d]
  exact of_decide_eq_true (read (v r b) _ _)

end Rule30.Quick.LampLoop.Pulse
