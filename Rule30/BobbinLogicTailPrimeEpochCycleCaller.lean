import Rule30.BobbinLogicTailPrimeEpochCycleHandoff

/-!
The same single-cell phase choice can trigger the three-register
write with no blank gap at all. Every sufficiently high station has
a phase where the second eastern input is low, so that opposite
phases really select hold and flip on arbitrary matching operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r k : Nat}

theorem caller (h : Drive x r 1 k) : Returns x (r+1) (2^(k+1)) := by
  have g := h.period 0
  rw [Ruler.origin,Nat.one_mul,Nat.zero_add] at g
  exact fun _ l => g _ (by omega)

theorem packed (x : Row) (r i : Nat) (s : Tape) :
    seed x (r+1) i s=install x r 1 i s := by
  funext z
  rw [seed,load,install,assemble,Nat.one_mul]
  simp only [show -↑(r+1:Nat)<z ↔ -↑r≤z by omega]

theorem quiet (h : Drive x r 1 (k+1)) :
    ∃i<2^(k+1), b x r i=false := by
  obtain ⟨i,l,a⟩ := (changing h).switch
  change choose x r i≠choose x r (i+2^k) at a
  rw [Nat.pow_succ]
  cases e : b x r i with
  | false => exact ⟨i,by omega,e⟩
  | true =>
    refine ⟨i+2^k,by omega,?_⟩
    cases f : b x r (i+2^k) with
    | false => rfl
    | true => exact False.elim (a ((legal x r i e).trans (legal x r _ f).symm))

theorem wire (x : Row) (r i : Nat) :
    choose x (r+1) i=(a x r i || b x r i) := by
  rw [control,a,b,b,show -↑(r+1:Nat)+1= -↑r by omega,
    show -↑(r+1:Nat)+2= -↑r+1 by omega]

theorem literal (h : Drive x r 1 (k+1)) :
    ∃i<2^(k+1), choose x (r+1) i≠choose x (r+1) (i+2^(k+1)) := by
  obtain ⟨i,l,q⟩ := quiet h
  have z := h.half i
  rw [Nat.one_mul] at z
  have u : b x r i=b x r (i+2^(k+1)) := z.2 _ (by omega)
  exact ⟨i,l,by rw [wire,wire,←u,q,Bool.or_false,Bool.or_false];exact z.1⟩

theorem Returns.first (h : Returns x r (2^(k+1))) (i : Nat) (s : Tape) :
    (register x r k i s 1).1=(s 0 ^^ choose x r i) := by
  rw [show 1=0+1 by rfl,h.run,start,Nat.add_zero]
  rfl

/-- A phase pair works simultaneously on every incoming payload.
Different raw A after the first command, and different raw Y after
the second exactly when the independent X selected this transition. -/
theorem select (h : Drive x r 1 (k+1)) :
    ∃i<2^(k+1), ∀ s : Tape,
    let j := i+2^(k+1)
    let u := seed x (r+1) i s
    let v := seed x (r+1) j s
    let d := register x (r+1) (k+1) i s
    let e := register x (r+1) (k+1) j s
    (u (-↑r)≠v (-↑r) ∧ ∀z, z≠ -↑r → u z=v z) ∧
    (d 1).1≠(e 1).1 ∧ ((d 2).2.2≠(e 2).2.2 ↔ s 0=s 1) := by
  obtain ⟨i,l,q⟩ := literal h
  refine ⟨i,l,fun s => ?_⟩
  dsimp only
  rw [packed,packed,(caller h).first,(caller h).first,
    (caller h).write,(caller h).write]
  refine ⟨h.switch _ _,fun w => q (Bool.xor_right_inj.mp w),?_⟩
  exact (show ∀u v w c d : Bool,c≠d →
    ((w ^^ ((u==v) && c))≠(w ^^ ((u==v) && d)) ↔ u=v) by decide) _ _ _ _ _ q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
