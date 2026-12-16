import Rule30.CopperAltoWire

/-! An idle interval of d+1 rounds obstructs the moving return after d rounds. Otherwise two consecutive stationary phases would be the same prefix of the common idle supply. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def spaced (u : Nat → Bool) (r : Nat → Nat) :=
  ∀d k,r d≤k → k≤r d+d → u k=false

def depth (r : Nat → Nat) (d : Nat) := 524288*(r d+1+d)

theorem returns (h : ready x u m) (n : Nat) :
    ∃s,ready (frame x n) (later u n) s := by
  obtain ⟨s,l,_⟩ := lockstep h
    (show Meter.Ready _ m from placed Meter.stock (Meter.phase m)) n
  exact ⟨s,l⟩

private theorem disagree (h : ready x u m) (l : u 0=false)
    (e : ∀j : Fin 11,run x 524288 j.val=x j.val) : False := by
  have a := step h
  rw [l] at a
  have z : Meter.phase m=Meter.phase (Meter.tick false m) := by
    apply (HiddenTile.Holly.Home.Nine.observed a (Meter.phase m)).mp
    intro j hj
    rw [e j]
    exact (HiddenTile.Holly.Home.Nine.observed h _).mpr rfl j hj
  exact (by decide +kernel : ∀s : Meter.Slot,Meter.phase s≠Meter.phase (Meter.tick false s)) m z

private theorem matched {a d k : Nat} (k' : k≤a+1)
    (e : ∀i≥-(↑(524288*(a+1+d)):Int),Ruler.frame x (524288*d) i=x i)
    (j : Fin 11) :
    frame x (k+d) j.val=frame x k (↑j.val-↑(524288*d)) := by
  have g := Ruler.same e (524288*k)
    (↑j.val-↑(524288*d)-↑(524288*k)) (by omega)
  rw [←Ruler.add,Ruler.frame,Ruler.frame,
    show ↑j.val-↑(524288*d)-↑(524288*k)+↑(524288*d+524288*k)=(↑j.val:Int) by omega,
    Int.sub_add_cancel,show 524288*d+524288*k=524288*(k+d) by omega] at g
  exact g

theorem changes {r : Nat → Nat} (h : ready x u m) (b : spaced u r) (d : Nat) (l : 0<d) :
    ¬∀i≥-(↑(depth r d):Int),Ruler.frame x (524288*d) i=x i := by
  intro e
  obtain ⟨s,g⟩ := returns h (r d+d)
  refine disagree g (b d _ (by rw [Nat.add_zero];omega) (by rw [Nat.add_zero];omega)) ?_
  intro j
  have z : frame x (r d+d+1)=run (frame x (r d+d)) 524288 := by
    rw [frame,Nat.mul_succ,run_add]
    rfl
  rw [←z,show r d+d+1=r d+1+d by omega,
    matched (Nat.le_refl _) e j,matched (k:=r d) (by omega) e j]
  let p : Int := ↑j.val-↑(524288*d)
  have q : p<0 := by unfold p;omega
  obtain ⟨_,a⟩ := returns h (r d+1)
  obtain ⟨_,c⟩ := returns h (r d)
  rw [a.base _ q,c.base _ q]
  apply stock_before (i:=d) _ (by unfold wire p;omega) q
  intro k hk
  rw [later,later,b d _ (by omega) (by omega),b d _ (by omega) (by omega)]

end Rule30.Copper.Alto
