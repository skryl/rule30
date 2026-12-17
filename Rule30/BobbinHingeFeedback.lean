import Rule30.BobbinHingeCarry

/-! The negative continuation of a delayed test can be an arbitrary switching array. Its physical launches are parsed on the same row. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Ring (Bank Pair stage)
open Fifo.Gear.Shunt (Visible page work Link Broadcast)
variable (q : Job) (f : Word → Bool) (x : Word) {w l r : Bank} {c : Pair}

theorem array (n : Nat) (w : Bank) :
    ∃q : Job,q.laps=n ∧ q.destination=Shunt.seed w :=
  let ⟨q,a,b,_⟩ := prepare n _ (Shunt.live w)
  ⟨q,a,b⟩

def sweepAt (w : Bank) (n : Nat) :=
  restart q f x+(Shunt.time w n-(Shunt.seed w).length)

theorem spacing (w : Bank) (n : Nat) :
    sweepAt q f x w (n+1)=sweepAt q f x w n+(work w+Ring.cost (stage n)) := by
  have g := Shunt.enough w n
  rw [sweepAt,sweepAt,Shunt.time]
  omega

theorem present (e : f x=false) (h : q.destination=Shunt.seed w) (n : Nat) :
    let t := sweepAt q f x w n
    n≤t ∧ n≤time (task q f) x t ∧
    Visible (seed q f x) w (stage n) t ∧ seen (task q f) x t (page (stage n) w) := by
  have g := Shunt.enough w n
  have z := continued q f x e (Shunt.time w n-(Shunt.seed w).length)
  have a := Shunt.runs w n
  rw [h,Nat.add_sub_of_le (by omega : (Shunt.seed w).length≤Shunt.time w n),a.atPhase,a.atWord] at z
  have u : n≤sweepAt q f x w n := by unfold sweepAt;omega
  have y := forever (task q f) x e (sweepAt q f x w n)
  exact ⟨u,Nat.le_trans u (elapsed _ _ y),⟨z.1,z.2⟩,read _ _ y z.2⟩

theorem connection (e : f x=false) (h : q.destination=Shunt.seed (l++c::r)) (n : Nat) :
    let w := l++c::r
    let i := stage n
    let t := sweepAt q f x w n
    let u := sweepAt q f x w (n+1)
    Link (seed q f x) t u i l c (Counter.value c n) ∧
    Broadcast (seed q f x) t u i l r c ∧
    ∀d,let z := Shunt.force (line source (seed q f x) t) i l d
       (∃a,line source a t=z) ∧ ∀a,line source a t=z → Link a t u i l c d := by
  have a := (present q f x e h n).2.2.1
  dsimp only
  rw [spacing,←Counter.state]
  exact ⟨Shunt.renew a,Shunt.broadcast a,Shunt.variations a⟩


end Rule30.ForwardLoom.Bobbin.Hinge
