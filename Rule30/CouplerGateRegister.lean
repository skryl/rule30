import Rule30.CouplerGatePattern

/-! A finite command-clocked reader. It stores a fixed shift
register and a phase, and is updated on every input bit. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def Memory (g : Nat) := Fin 8 × (Fin (g+13) → Option Bool)

def start (g : Nat) : Memory g := (0,fun _ => none)

def push (g : Nat) (x : Memory g) (b : Bool) : Memory g :=
  (⟨(x.1.val+1)%8,by omega⟩,fun i =>
    if i.val=0 then some b else x.2 ⟨i.val-1,by omega⟩)

def register (g : Nat) (s : Nat → Bool) : Nat → Memory g
  | 0 => start g
  | t+1 => push g (register g s t) (s t)

def ready (g : Nat) (x : Memory g) : Bool :=
  let up := fun i => x.2 i==some true
  x.1.val==(g+13)%8 && (x.2 ⟨g+12,by omega⟩).isSome &&
    (up ⟨g+10,by omega⟩ || up ⟨g+9,by omega⟩) &&
    (up ⟨g,by omega⟩ || up ⟨g-1,by omega⟩) && x.2 ⟨0,by omega⟩==some false

theorem phase (g : Nat) (s : Nat → Bool) (t : Nat) : (register g s t).1.val=t%8 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((register g s t).1.val+1)%8=(t+1)%8
    rw [ih,Nat.mod_add_mod]

theorem history (g : Nat) (s : Nat → Bool) (t : Nat) (i : Fin (g+13)) :
    (register g s t).2 i=if i.val<t then some (s (t-1-i.val)) else none := by
  induction t generalizing i with
  | zero => rw [if_neg (by omega)];rfl
  | succ t ih =>
    rw [register,push]
    dsimp only
    by_cases z : i.val=0
    · rw [if_pos z,if_pos (by omega),z];simp
    rw [if_neg z,ih]
    dsimp only
    rw [show t-1-(i.val-1)=t+1-1-i.val by omega]
    split <;> split <;> first | rfl | omega

theorem readBack (g : Nat) (a : 1≤g) (s : Nat → Bool) (i : Nat) :
    ready g (register g s (8*i+13+g))=window g s (8*i) := by
  unfold ready
  simp only [phase,history]
  simp [show (8*i+13+g)%8=(g+13)%8 by omega,
    show g+12<8*i+13+g by omega,show g+10<8*i+13+g by omega,
    show g+9<8*i+13+g by omega,show g<8*i+13+g by omega,
    show g-1<8*i+13+g by omega,show 0<8*i+13+g by omega,
    show 8*i+12+g-(g+10)=8*i+2 by omega,
    show 8*i+12+g-(g+9)=8*i+3 by omega,show 8*i+13+g-1-g=8*i+12 by omega,
    show 8*i+12+g-(g-1)=8*i+13 by omega,show 8*i+13+g-1=8*i+12+g by omega,window]

theorem accepts (g : Nat) (a : 1≤g) (s : Nat → Bool) (t : Nat) :
    ready g (register g s t)=true ↔ ∃i,t=8*i+13+g ∧ window g s (8*i)=true := by
  constructor
  · intro p
    have e := p
    simp only [ready,Bool.and_eq_true,beq_iff_eq,phase] at e
    have h := e.1.1.1.1
    have l := e.1.1.1.2
    rw [history] at l
    dsimp only at l
    split at l
    · have q : t=8*((t-(13+g))/8)+13+g := by omega
      exact ⟨_,q,by rw [q,readBack _ a] at p;exact p⟩
    contradiction
  rintro ⟨i,rfl,z⟩
  rw [readBack _ a,z]

end Rule30.Coupler.Gate
