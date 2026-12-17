import Rule30.BobbinChorusClass

/-! A single phase-four command contains forty-three complete blocks of joint tap assignments. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def span (i : Nat) := rank i (limit i)
def visit (i : Nat) (q : Fin 256) (m : Nat) := tick i+q.val+256*m

theorem writes (h : leader i) :
    ∃ v,Pin.tape i=true::v ∧ Pin.tape (i+1)=v++Z := by
  have u := h.head
  change (Pin.tape i).head?=some true at u
  cases e : Pin.tape i with
  | nil => rw [e] at u;cases u
  | cons b v =>
    rw [e,List.head?_cons,Option.some.injEq] at u
    subst b
    refine ⟨v,rfl,?_⟩
    unfold Pin.tape at *
    rw [Seam.transition _ _ e,h.phaseAt]
    rfl

theorem duration (h : leader i) :
    tick (i+1)=tick i+256*(2^i+43*2^span i) := by
  obtain ⟨v,e,f⟩ := writes h
  have a := Pin.date true true (Pin.forever i)
  have b := Pin.date true true (Pin.forever (i+1))
  have g : span i=i+1+v.length+1 := by
    unfold span rank limit
    rw [e,List.length_cons]
    omega
  unfold Pin.tape at e f
  rw [e] at a
  rw [f] at b
  have c := (Queue.Binary.crossed source i true v).2
  have u : Queue.Binary.emit source i true=Z := by
    have p : Queue.phase source (3*i)=Fifo.phase i := by
      apply Fin.ext
      simp [Queue.phase,Fifo.phase,source]
    rw [Queue.Binary.emit,Queue.production,if_pos rfl,p,h.phaseAt]
    rfl
  rw [Queue.Binary.cost,u,Queue.Binary.pop,if_pos rfl,Nat.mul_one,
    show body Z=43 by decide,←Nat.pow_succ,Nat.succ_eq_add_one,←g,←b,←a] at c
  unfold Echo.tick Pin.time Pin.rate
  omega

theorem deadline (h : leader i) (q : Fin 256) (l : m<43*2^span i) :
    tick i≤visit i q m ∧ visit i q m+1<tick (i+1) := by
  rw [duration h]
  have := Nat.two_pow_pos i
  unfold visit
  omega

theorem during (h : pending i k) :
    11≤depth i k ∧ depth i k<due (delay i) ∧
    tick (i+1)<tick (i+k) ∧ tick (i+k)<due (delay i) ∧
    due (delay i)≤mark (delay i) (depth i k) := by
  obtain ⟨a,b,e,_⟩ := h
  have z : k<limit i := (List.getElem?_eq_some_iff.mp e).choose
  have g := (reach (n:=0) (r:=rank i k) (by unfold rank;omega)).1
  have l := strict (j:=rank i k) (k:=rank i (limit i)) (by unfold rank;omega) (by unfold rank;omega)
  have u : tick (i+1)<tick (i+k) := Pin.order (by omega)
  have v : tick (i+k)<tick (i+limit i) := Pin.order (by omega)
  have r := (Crossing.appointment (delay i)).1
  have f : delay i=tick (i+limit i)+lag (rank i (limit i)) := rfl
  unfold depth mark
  unfold rank at *
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
