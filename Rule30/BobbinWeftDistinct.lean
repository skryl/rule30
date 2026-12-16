import Rule30.BobbinWeftRay

/-! The finite patch really distinguishes the payload. We do not
treat a shifted moving observation of one initial row as a new input. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Queue.Binary (age body)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y z : Word)

theorem top (i : Int) (h : 0≤i) :
    let b := rig p x y.length
    row p x y (b.point (date p x y 0) (b.crown+i))=b.socket.base i := by
  let b := rig p x y.length
  have f : (b.clock (seed p x y)).row (b.stamp (seed p x y) 0) (b.crown+i)=
      b.line (b.crown+i) := by
    rw [b.row_eq]
    exact b.baseClock.fixed _ _ (by change b.crown≤_;omega)
  change run b.row (b.commandAt (seed p x y) 0)
    (b.point (b.commandAt (seed p x y) 0) (b.crown+i))=b.socket.base i
  rw [b.moving,f,b.header _ (by omega),Board.top,show b.crown+i-b.crown=i by omega]

theorem delay (m : y.length=z.length)
    (q : age 0 (seed p x y)<age 0 (seed p x z)) :
    row p x y≠row p x z := by
  intro u
  let b := rig p x y.length
  have a : date p x y 0+b.socket.width<date p x z 0 := by
    rw [dateEq _ _ _ (through _ _ _ (Nat.zero_le _)),dateEq _ _ _ (through _ _ _ (Nat.zero_le _)),←m]
    have v := Nat.mul_le_mul_left b.rate q
    rw [Nat.mul_succ] at v
    have d : b.socket.width<b.rate := by
      let q := b.socket
      have t : q.halves<2^q.halves := Nat.lt_two_pow_self
      have g : 2^(q.halves+1)≤b.rate := Nat.pow_le_pow_right (by decide)
        (show q.halves+1≤q.power by unfold Copper.GuardFork.Socket.power;omega)
      have h : b.socket.width≤2*q.halves := by unfold q Copper.GuardFork.Socket.halves;omega
      rw [Nat.pow_succ] at g
      omega
    change b.rate*age 0 (seed p x y)+b.socket.width<b.rate*age 0 (seed p x z)
    omega
  let i : Int := ↑(date p x z 0)-↑(date p x y 0)
  have n : ↑b.socket.width≤i := by unfold i;omega
  have r := top p x y i (by omega)
  have s := top p x z 0 (by decide)
  dsimp only at r s
  rw [←m] at s
  have f : b.point (date p x y 0) (b.crown+i)=b.point (date p x z 0) (b.crown+0) := by
    unfold Board.point i
    omega
  rw [u,f,s,b.socket.north _ n] at r
  exact Bool.false_ne_true r.symm

theorem inject (m : y.length=z.length) (q : row p x y=row p x z) :
    seed p x y=seed p x z := by
  rcases Nat.lt_trichotomy (age 0 (seed p x y)) (age 0 (seed p x z)) with v|v|v
  · exact (delay _ _ _ _ m v q).elim
  · apply Queue.Binary.injective
    rw [age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at v
    omega
  exact (delay _ _ _ _ m.symm v q.symm).elim

theorem distinguishes (mode : p.raw=false) (e : p.accept x=false) (m : y.length=z.length)
    {i : Nat} {b d : Bool} (a : (data p x y)[i]?=some b)
    (f : (data p x z)[i]?=some d) (h : b≠d) : row p x y≠row p x z := by
  intro g
  obtain ⟨u,r⟩ := (real p x y mode e a 0).2.1
  obtain ⟨v,s⟩ := (real p x z mode e f 0).2.1
  have j : choose p x z i 0=choose p x y i 0 := by unfold choose entry launch;rw [m]
  rw [j,←inject _ _ _ _ m g,r] at s
  exact h (List.cons.inj s).1

end Rule30.ForwardLoom.Bobbin.Weft
