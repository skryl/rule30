import Rule30.QueueDialPassage
import Rule30.CompassQueueBinaryDrift

/-! The pulse and the upper header are fixed before selecting
any of the stations on a ray. The current header carries 001, 010
and the empty appendant. Its moving period is two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (rewind restored)
open Latch (translate move)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def table : CTS.Program :=
  ⟨3,by decide,fun i => if i.val=0 then [false,false,true] else
    if i.val=1 then [false,true,false] else []⟩

def model := lay 0 11 0x140adb

theorem packet : Tower.Sentry.Canal.Pulse model 0 := by
  refine ⟨lower _ _ _,?_⟩
  intro i l
  rw [model,Tower.Sentry.Canal.upper]
  exact (by decide +kernel : ∀ j:Fin 16,
    (0xadb:Nat).testBit j.val=(0x140adb:Nat).testBit j.val) ⟨i,l⟩

theorem top : Fast.Top model 17 20 := by
  intro i
  rw [model,show (17:Int)+↑i=0+1+↑(16+i:Nat) by omega,Tower.Sentry.Canal.upper,
      ←Nat.testBit_shiftRight]
  rfl

private theorem west : Lower model (-82) 0 := packet.1.west.west.phase (by decide)

private theorem period : Binary.Drift.West model (-533) 533 := by
  refine ⟨by decide,?_⟩
  intro i h
  obtain ⟨n,rfl⟩ : ∃n:Nat,i=0-↑(n+533:Nat) := ⟨(-i-533).toNat,by omega⟩
  rw [show (0:Int)-↑(n+533:Nat)+533=0-↑n by omega,packet.1,packet.1,
    Tower.Sentry.Canal.ground,Tower.Sentry.Canal.ground,field,field,periodic]

def ref : Fast.Clock where
  x := model
  d := 17
  P := 2
  E := 0
  B := fun j => witness (-82) 17 (2^(1+j))
  H i h := top.returns (k:=0) (P:=2) (by decide) i (by omega)
  L j := by
    have a := west.changed 17 (1+j)
    rw [Nat.pow_add] at a ⊢
    exact a

def depth (j : Nat) := (-ref.tap j).toNat

theorem bounds (j : Nat) : j≤depth j+17 ∧ depth j≤533+4*2^j := by
  have a : ref.tap j≤17-↑j := by
    induction j with
    | zero => rw [Fast.Clock.tap,show ref.d=17 by rfl];omega
    | succ j ih => have := ref.decrease j;omega
  have b := Binary.Drift.rightmost period
    (show Rightmost (frame model (2*2^j)) model (ref.tap j) from ref.change j)
  unfold depth
  omega

variable (T R : Nat)

def edge := origin T R+21
def prep := rewind (translate (origin T R) model) (edge T R) T
def header := origin T R+17-↑T

private theorem finite : ∀i>edge T R,translate (origin T R) model i=false := by
  intro i l
  obtain ⟨k,e⟩ : ∃k:Nat,i-origin T R=17+↑k :=
    ⟨(i-origin T R-17).toNat,by unfold edge at l;omega⟩
  rw [translate,e,top]
  have a : 5≤k := by unfold edge at l;omega
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 20<2^5)
    (Nat.pow_le_pow_right (by decide) a))

theorem restoration : run (prep T R) T=translate (origin T R) model :=
  (restored (finite T R) T).1

theorem stands : ready (prep T R) T R := by
  rw [ready,restoration]
  constructor
  · intro i
    rw [translate,show origin T R-↑i-origin T R=0-↑i by omega,packet.1]
  intro i h
  rw [translate,show origin T R+1+↑i-origin T R=0+1+↑i by omega]
  exact packet.2 i h

private theorem turnBack (e : T%2=0) : Ray.walk 20 T=20 := by
  have q (k : Nat) : Ray.walk 20 (2*k)=20 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Ray.walk,Ray.walk,ih];rfl
  rw [show T=2*(T/2) by omega]
  exact q _

theorem cap (e : T%2=0) : Fast.Top (prep T R) (header T R) 20 := by
  apply Tower.Sentry.Canal.Edge.recoverTop (x:=prep T R) (t:=T)
    ⟨edge T R-↑T,fun i hi => (restored (finite T R) T).2 0 (by omega) i (by omega)⟩
  intro i
  rw [frame,restoration,turnBack _ e,translate,
    show header T R+↑i+↑T-origin T R=17+↑i by unfold header;omega,top]

def base (e : T%2=0) : Fast.Clock where
  x := prep T R
  d := header T R
  P := 2
  E := 0
  B := fun j => witness 0 (header T R) (2^(1+j))
  H i h := (cap T R e).returns (k:=0) (P:=2) (by decide) i (by omega)
  L j := by
    have a := (lowerZero (stands T R)).changed (header T R) (1+j)
    rw [Nat.pow_add] at a ⊢
    exact a

variable (e : T%2=0)

theorem loaded : Binary.Loaded (base T R e) table := by
  have q : (List.ofFn fun i : Fin (Fast.raw table).length =>
      (20:Nat).testBit i.val)=Fast.raw table := by decide +kernel
  apply Eq.trans _ q
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact cap T R e i.val

private theorem commute (x : Row) (u d : Nat) :
    run (frame x d) u=frame (run x u) d := by
  funext i
  rw [frame,←run_add]
  have a := congrFun (Ruler.add x d u).symm (i-↑u)
  rw [frame,Int.sub_add_cancel,frame,show i-↑u+↑(d+u:Nat)=i+↑d by omega,Nat.add_comm d] at a
  exact a

theorem tapping (j : Nat) :
    (base T R e).tap j+↑T=origin T R+ref.tap j := by
  have a : Rightmost (frame (prep T R) (2*2^j)) (prep T R) ((base T R e).tap j) :=
    (base T R e).change j
  have y := a.after T
  rw [commute,restoration] at y
  apply y.unique
  have c : Rightmost (frame model (2*2^j)) model (ref.tap j) := ref.change j
  constructor
  · rw [frame,move,translate,translate,
      show origin T R+ref.tap j+↑(2*2^j:Nat)-origin T R=ref.tap j+↑(2*2^j:Nat) by omega,
      show origin T R+ref.tap j-origin T R=ref.tap j by omega]
    exact c.1
  intro i h
  rw [frame,move,translate,translate,show i+↑(2*2^j:Nat)-origin T R=i-origin T R+↑(2*2^j:Nat)
    by omega]
  exact c.2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Corridor
