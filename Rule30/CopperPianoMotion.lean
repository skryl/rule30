import Rule30.CopperPianoBoard

/-! On one orbit the same physical bits supply actual pop decisions and launch a stationary packet. A first occurrence just before any genuine command forces both its index and its full tape. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (q : Socket) (u : Word)
def moving (j : Nat) : Row := fun i => frame (board q u) (q.time u j) (i-base q)
def atSite (j : Nat) := (Chant.reader q u).tap (j+1)-base q+↑(q.time u j)
def reading (j : Nat) := run (board q u) (q.time u j) (atSite q u j)

theorem aligned (j : Nat) : moving q u j=Chant.moving q u j := by
  funext i
  rw [moving,Chant.moving,frame,frame,translateBy]
  congr 1
  unfold offset
  omega

theorem physical (j : Nat) (a : live q.prog u (j+1)) :
    let c := Chant.reader q u
    let x := moving q u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(state q.prog u j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape q.prog) x v ↔ v=t) ∧
        q.time u j+q.period*t=q.time u (j+1) := by
  dsimp only
  rw [aligned]
  exact Chant.simulation q u j a

theorem bit {j : Nat} (a : live q.prog u (j+1)) (l : j≤q.command) :
    (state q.prog u j).tape.head?=some (reading q u j) := by
  rw [Chant.literal q u l a,Chant.raw,reading,translateBy]
  have p : offset q+atSite q u j=Chant.atSite q u j := by
    unfold offset atSite Chant.atSite
    omega
  rw [p]

theorem cost {j : Nat} (a : live q.prog u j) :
    age 0 u+q.strobe u j=age j (state q.prog u j).tape :=
  (Queue.Binary.reaches (c:=Chant.reader q u) rfl a).2.1

theorem direct (h : q.time u q.command=q.tick) : atSite q u q.command=port q := by
  have g := Chant.site q u h
  have p := position q
  unfold atSite
  unfold Chant.atSite at g
  unfold offset at p
  omega

/-- First occurrence of 01 within 128 ticks up to and including a given moment. -/
def recent (x : Row) (t : Nat) :=
  ∃s,Watched.Control.First x s ∧ s≤t ∧ t≤s+128

variable {q u}
theorem around (h : Ready q u) (t : Nat) : recent (board q u) t ↔ closeAt q t := by
  have a := report h
  refine ⟨?_,fun e => ⟨_,a,e⟩⟩
  rintro ⟨s,b,e,g⟩
  have f : s=due q :=
    Nat.le_antisymm (Nat.le_of_not_gt fun z => b.2 _ z a.1) (Nat.le_of_not_gt fun z => a.2 _ z b.1)
  rw [f] at e g
  exact ⟨e,g⟩

theorem synchrony {i : Nat} (h : Ready q u) (l : 128<q.period) (a : live q.prog u i) :
    recent (board q u) (q.time u i) ↔ i=q.command+1 ∧ (state q.prog u i).tape=successorWord :=
  (around h _).trans (nextAge h l (cost q u a))

end Rule30.Copper.Piano
