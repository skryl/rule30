import Rule30.TagRelaySixteenPass

/-! An eastbound marker determines the entire future of the
physical site it crosses. Relative to the unperturbed stock exactly
seven samples differ, independently of the material on the east. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile
open Rotor.Front.Pair.Compass (stock bit Lane Aligned)
open Ruler (frame)
open Rule30.Packet (Has evolve)
open Plan.Packed (pack pack_lt pack_bit join)
open HiddenTile.Holly.Home.Four (Nibble)

def change (t : Nat) := decide (t=0 ∨ t=2 ∨ t=4 ∨ t=5 ∨ t=11 ∨ t=13 ∨ t=15)
def wave (t : Nat) := bit (93+10*t) ^^ change t

theorem tail {t : Nat} (l : 16≤t) : wave t=bit (93+10*t) := by
  unfold wave change
  rw [decide_eq_false (by omega),Bool.xor_false]

private def reach (u : Nat) := u/10+u%10
private def known (u : Nat) := pack
  (fun k => if k=reach u then false else bit (93-↑(reach u)+k)) (reach u+2)
private def missing (u : Nat) := 2*(u%10)+1-(reach u+2)
private def sample (u v : Nat) := evolve (join 1 (reach u+2) (known u) v) (u%10)

set_option maxRecDepth 9000
set_option maxHeartbeats 60000000

private theorem small : ∀u : Fin 100,∀v : Fin (2^missing u.val),
    (sample u.val v.val).testBit 0=wave u.val := by decide +kernel

variable {x : Row} {a : Nat} {z : Int} {i : Nibble}

private theorem segment (g : Lane .right x a (z-3)) (u : Nat) :
    Has (frame x (10*(u/10))) (z-u) (reach u+2) (known u) := by
  have e := (g.right (u/10)).1
  have b := g.1
  change (95+(z-3)+11*a)%101=90 at b
  intro j l
  rw [known,pack_bit,decide_eq_true l,Bool.true_and,Ivy.reached e _ (by unfold reach at l;omega)]
  have w : z-↑u+j=z-3-9*↑(u/10:Nat)+3 ↔ j=reach u := by unfold reach;omega
  simp only [w]
  rw [stock,bit.same (i:=95+(z-↑u+j)+11*↑(a+10*(u/10):Nat)) (j:=93-↑(reach u)+j) (by unfold reach;omega)]

private theorem nearby (g : Lane .right x a (z-3)) (u : Nat) (l : u<100) :
    run x u z=wave u := by
  let f := frame x (10*(u/10))
  let j := z-u+↑(reach u+2:Nat)
  let v := pack (fun k => f (j+k)) (missing u)
  have w : Has f j (missing u) v := by
    intro k h
    simp [v,pack_bit,h]
  have q := ((segment g u).append w).after (m:=1) (u%10) (by unfold missing;omega)
  have b : (sample u v).testBit 0=wave u :=
    small ⟨u,l⟩ ⟨v,pack_lt _ _⟩
  rw [←b,sample,q 0 (by decide)]
  have h := congrFun (Ruler.add x (10*(u/10)) (u%10)) (z-u)
  rw [show 10*(u/10)+u%10=u by omega,frame,frame,show z-↑u+↑u=z by omega] at h
  simpa using h

theorem crossing (g : Lane .right x a (z-3)) (u : Nat) :
    run x u z=wave u := by
  by_cases l : u<100
  · exact nearby g u l
  have b := g.1
  change (95+(z-3)+11*a)%101=90 at b
  have e := Ivy.secure g (u/10+1) u (by omega) (z-u) (by omega)
  rw [frame,show z-↑u+↑u=z by omega,stock,bit.same (j:=93+10*u) (by omega)] at e
  exact e.trans (tail (by omega)).symm

def due (i : Nibble) := 2564-101*delay i
def steps (i : Nibble) := (-(gap i)-tick i).toNat

theorem timing (i : Nibble) :
    tick i+10*steps i=due i ∧ gap i-9*steps i= -(due i:Int) ∧
    due i+101*delay i=2564 ∧
    (95+11*47+10*↑(due i))%101=93 ∧
    tick i≤974 ∧ -1133≤gap i ∧ gap i+tick i≤ -42 :=
  by decide +revert +kernel

theorem due_inj (i j : Nibble) : due i=due j ↔ i=j := by
  rw [←distinct]
  have := timing i
  have := timing j
  omega

theorem Trigger.arrive (h : Trigger x i) :
    Lane .right (frame x (due i)) (47+due i) (-(due i:Int)-3) := by
  have g : Lane .right (frame x (tick i)) (47+tick i) (gap i-3) := h.entered.2
  have q := (g.right (steps i)).1
  have b := timing i
  rwa [←Ruler.add,Nat.add_assoc,b.1,show gap i-3-9*↑(steps i)= -(due i:Int)-3 by omega] at q

theorem Trigger.wave (h : Trigger x i) (u : Nat) : run x (due i+u) 0=Sixteen.wave u := by
  have e := crossing h.arrive u
  have v : frame x (due i)=Fir.view (run x (due i)) (due i) := by
    funext j
    rw [frame,Fir.view,Int.add_comm]
  rwa [v,Fir.view_run,←run_add,Fir.view,show (due i:Int)+ -↑(due i)=0 by omega] at e

end Rule30.TagRelay.Sixteen
