import Rule30.CouplerStripeIgnitionChoose

/-! With literal sites 16 and 17, the first 0010 command
after the OR signal has three distinct physical exits on the three
live input pairs. The fourth pair never issues that command. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def moment (d q : Bool) := if d then (if q then 13 else 11) else 12
def location (d : Bool) := if d then 7 else 8
def destination (d q : Bool) : Port :=
  if d then (if q then .high else .ready) else .clear

private def on (w : Word) :=
  !(atBit w 0) && !(atBit w 1) && atBit w 2 && !(atBit w 3)

private theorem exact (w : Word) : on w=true ↔ Pair w true false := by
  simp [on,Pair,Ready,and_assoc]

private theorem first : ∀d q : Bool,(d || q)=true →
    let t := moment d q
    let w := data 1 d q t
    edge 1 d q t=location d ∧ on w=true ∧ route w=destination d q ∧
      ∀u : Fin 13,7≤u.val → u.val<t → on (data 1 d q u.val)=false := by
  decide +kernel

theorem dispatch {d q : Bool} (h : (d || q)=true) :
    let t := moment d q
    edge 1 d q t=location d ∧ Choice 1 d q t (destination d q) ∧
      ∀s : Nat,10<s → s<4+t → ∀i,¬Mark (run (field 1 d q) s) i true false := by
  obtain ⟨e,a,b,g⟩ := first d q h
  refine ⟨e,by rw [←b];exact act ((exact _).mp a),?_⟩
  intro s l r i p
  have m : moment d q≤13 := by cases d <;> cases q <;> decide
  let u : Fin 13 := ⟨s-4,by omega⟩
  have c := g u (by dsimp [u];omega) (by dsimp [u];omega)
  rw [show s=4+u.val by dsimp [u];omega] at p
  have k := (picture 1 d q u.val).command
    (y:=run (field 1 d q) (4+u.val)) (j:=i) (fun _ _ => rfl) (Int.le_refl _)
  exact Bool.false_ne_true (c.symm.trans ((exact _).mpr (k.mp p).2))

theorem distinct : ∀d q a b : Bool,(d || q)=true → (a || b)=true →
    destination d q=destination a b → d=a ∧ q=b := by decide

end Rule30.WriteChain.Ignition
