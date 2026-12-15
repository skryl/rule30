import Rule30.WatchHeadGaugeWrite

/-! Consecutive pairs of instructions implement a signed change of
one, zero or minus one per fixed 1,351-tick interval. There is no
upper bound on the physical lag represented by a port. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def ticksAt (i : Nat) := 1351*i+668
def rayAt (i : Nat) : Int := -962*(2*↑i+1)

def delta (k : Nat) (a b : Bool) := k+1-(a.toNat+b.toNat)

variable {x : Row} {j : Int} {q : Bool} {s : Tape} {k : Nat}

theorem countdown (h : Port x j k q s) (r : Nat) (l : r≤k) :
    Port (frame x (15*r)) j (k-r) q s := by
  have e := h.advance (15*r) (by omega)
  rwa [show 15*k-15*r=15*(k-r) by omega] at e

theorem Port.release (h : Port x j k q s) : Live (frame x (15*k)) j q s := h.ready

theorem Port.delivery (u : Job) (h : Port x j k q (u.build s)) :
    Live (frame x (15*k+cost (u.act q))) (j-962) (u.act q) s := by
  rw [add]
  exact timed _ h.release

theorem Port.pair (u v : Job) (h : Port x j k q (u.build (v.build s)))
    (g : 0<k ∨ (u.act q && v.act (u.act q))=false) :
    let a := u.act q
    let b := v.act a
    Port (frame x 1351) (j-1924) (delta k a b) b s := by
  let a := u.act q
  let b := v.act a
  have e := (h.job u).job v
  have r : 15*k+cost a+cost b=1351+15*delta k a b := by
    change 0<k ∨ (a && b)=false at g
    revert g
    cases a <;> cases b <;> simp [delta,cost] <;> omega
  change Due x (j-962-962) (15*k+cost a+cost b) b s at e
  rw [r,show j-962-962=j-1924 by omega] at e
  have d := e.advance 1351 (by omega)
  rwa [Nat.add_sub_cancel_left] at d

theorem portAt (a : Program) (i : Nat) (l : a.length=2*i+1)
    (g : 0≤balance 1 q a) (h : Live x 0 q (load a s)) :
    Port (frame x (ticksAt i)) (rayAt i) ((balance 1 q a)/2).toNat (answer q a) s := by
  have e := due a h
  have p := (count q a).1
  have r : elapsed q a=ticksAt i+15*((balance 1 q a)/2).toNat := by
    unfold balance ticksAt at *
    omega
  rw [r,show (0:Int)-962*↑a.length=rayAt i by unfold rayAt;omega] at e
  have d := e.advance (ticksAt i) (by omega)
  rwa [Nat.add_sub_cancel_left] at d

theorem siteAt (i : Nat) : point (ticksAt i)+4=rayAt i+↑(ticksAt i) := by
  unfold point ticksAt rayAt
  omega

theorem onOrbit (a : Program) (i : Nat) (l : a.length=2*i+1)
    (g : 0≤balance 1 q a) (h : Live x 0 q (load a s)) :
    let t := ticksAt i
    let y := point t+4
    let zero := decide (balance 1 q a=0)
    run x t y=false ∧ run x t (y+1)=zero ∧
    run x (t+1) y=(!zero) ∧ run x (t+2) (y-1)=zero ∧
    run x (t+3) y=(!zero) ∧ run x (t+3) (y+1)=(!zero) := by
  have p := (portAt a i l g h).probe
  have b := p.address
  let k := ((balance 1 q a)/2).toNat
  have z : decide (k=0)=decide (balance 1 q a=0) := by
    apply decide_eq_decide.mpr
    unfold k balance at *
    omega
  have y : decide (0<k)=(!decide (balance 1 q a=0)) := by
    rw [←z];cases k <;> simp
  have a0 := p.1
  have a1 := p.2.1
  have a2 := b.2.2.1
  have a3 := b.2.2.2.1
  have a4 := b.2.2.2.2.1
  have a5 := b.2.2.2.2.2
  have turn (n : Nat) (v : Int) : run (frame x (ticksAt i)) n v=
      run x (ticksAt i+n) (v+↑(ticksAt i)) := by
    have u := congrFun (add x (ticksAt i) n) (v-↑n)
    simpa only [frame,Int.sub_add_cancel,show v-↑n+↑(ticksAt i+n:Nat)=v+↑(ticksAt i) by omega]
      using u.symm
  rw [turn] at a2 a3 a4 a5
  dsimp only
  rw [siteAt]
  unfold k at z y
  rw [z] at a1 a3
  rw [y] at a2 a4 a5
  refine ⟨a0,?_,a2,?_,a4,?_⟩
  · rw [show rayAt i+↑(ticksAt i)+1=rayAt i+1+↑(ticksAt i) by omega]
    exact a1
  · rw [show rayAt i+↑(ticksAt i)-1=rayAt i-1+↑(ticksAt i) by omega]
    exact a3
  rw [show rayAt i+↑(ticksAt i)+1=rayAt i+1+↑(ticksAt i) by omega]
  exact a5

end Rule30.HeadGauge
