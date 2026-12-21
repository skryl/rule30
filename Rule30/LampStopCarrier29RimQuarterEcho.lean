import Rule30.LampStopCarrier29RimQuarterRepeat

/-! Blank-west realization of the repeated accumulator. A single intervention
on the computed high bit changes three disjoint receiving writes on every
return of the finite strip. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
namespace Adjust.Quarter.Register
open Output (Script)

variable {x y : Row} {n P k w : Nat} {d : Bool}

def Covers (x y : Row) (n : Nat) := ∀i≥-↑(n+8:Nat), x i=y i

theorem Covers.trit_eq (h : Covers x y n) (u : Nat) : trit x n u=trit y n u := by
  rw [Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same h u (1-↑n) (by omega),Ruler.same h u (2-↑n) (by omega)]

theorem Covers.shifted (h : Covers x y n) (u : Nat) :
    Covers (frame x u) (frame y u) n := Ruler.same h u

theorem Active.same (a : Active x n d k w) (h : Covers y x n) : Active y n d k w := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l
    exact (h.trit_eq i).trans (a.carry.silent i l)
  · intro i l
    exact ((h.shifted _).trit_eq i).trans (a.carry.fresh i l)
  intro i l
  exact (Ruler.same h _ _ (by omega)).trans (a.initial i l)

theorem Returns.same (h : Returns x (-↑(n+8:Nat)) P) (e : Covers y x n) :
    Returns y (-↑(n+8:Nat)) P := by
  intro t i l
  rw [Ruler.same e _ _ l,Ruler.same e _ _ l,h _ _ l]

theorem Active.recurs (a : Active x n d k w) (h : Returns x (-↑(n+8:Nat)) P) (i : Fin 3) :
    let z := contactRow x d k
    ∃t : Fin 9,Window i t.val ∧ ∀r : Nat,
      wrote z n (r*P+t.val)=frame z t.val (-↑(n+8:Nat)) ∧
      wrote (flip z n) n (r*P+t.val) ≠ wrote z n (r*P+t.val) := by
  obtain ⟨t,l,c⟩ := a.used i
  refine ⟨t,l,fun r => ?_⟩
  have e := (h.later (departure d k+8)).more r
  unfold contactRow at c ⊢
  have q := e t.val (-↑(n+7:Nat) : Int) (by omega)
  rw [c] at q
  exact ⟨(taking q).trans (e t.val _ (Int.le_refl _)),changed q⟩

namespace Echo

def port (v : List Bool) (u : Script) := Output.cut v u+9717

def patch (v : List Bool) (u : Script) (d : Bool) (w : Nat) :=
  load v u d (start d w (fun _ => false))

def closed (v : List Bool) (u : Script) (d : Bool) (w : Nat) : Row := fun i =>
  if -↑(port v u+8:Nat)≤i then patch v u d w i else false

def period (n : Nat) := 29*2^(n+27)

variable (v : List Bool) (u : Script) (d : Bool) (w : Nat)

theorem cover : Covers (closed v u d w) (patch v u d w) (port v u) := by
  intro i l
  exact if_pos l

theorem blank (i : Int) (l : i< -↑(port v u+8:Nat)) : closed v u d w i=false :=
  if_neg (by omega)

theorem stock (i : Int) (l : 19≤i) : closed v u d w i=Carrier29.east 0 (i+1).toNat := by
  rw [cover v u d w i (by omega),patch,load,Rearm.arm,if_neg (by omega),
    Carrier29.board,if_pos (by omega),Carrier29.tip,if_neg (by omega)]

theorem live :
    Active (frame (closed v u d w) (Output.time v u)) (port v u) d (Output.value v u) w := by
  refine Active.same ?_ ((cover v u d w).shifted _)
  apply fitted (s:=fun _ => false)
  rw [Output.time,Ruler.add]
  exact u.run (Rearm.arm_read _ _)

theorem returns :
    Returns (closed v u d w) (-↑(port v u+8:Nat)) (period (port v u)) := by
  refine Returns.same ?_ (cover v u d w)
  rw [show (-↑(port v u+8:Nat) : Int) = 19-↑(port v u+27:Nat) by omega]
  exact (eastReturns v _).strip _

theorem writes (i : Fin 3) :
    let n := port v u
    let z := contactRow (frame (closed v u d w) (Output.time v u)) d (Output.value v u)
    ∃t : Fin 9,Window i t.val ∧ ∀r : Nat,
      wrote z n (r*period n+t.val)=frame z t.val (-↑(n+8:Nat)) ∧
      wrote (flip z n) n (r*period n+t.val) ≠ wrote z n (r*period n+t.val) :=
  (live v u d w).recurs ((returns v u d w).later _) i

end Echo
end Adjust.Quarter.Register
end Rule30.LampStop.Carrier29.Rim
