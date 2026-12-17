import Rule30.BobbinHingeChoice

/-! Delayed control on the original five, with one fixed 01 detector. Holding the tail fixed at the late test and changing just the head reverses source exhaustion in both directions. The counterfactual leaves the unmodified physical trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear.Ring (Bank)
open Junction (Truth)
variable (q : Job) (f : Word → Bool) (x : Word)

theorem programmable (n : Nat) (u : Word) (h : ∀i,line source u i≠[]) :
    ∃q : Job,q.laps=n ∧ q.destination=u ∧ Truth q := Junction.prepare n u h

theorem switches (n : Nat) (w : Bank) :
    ∃q : Job,q.laps=n ∧ q.destination=Fifo.Gear.Shunt.seed w ∧ Truth q :=
  programmable n _ (Fifo.Gear.Shunt.live w)

theorem causal (g : Truth q) :
    let p := task q f
    let j := control q f x.length
    Command p x j 3 (f x) [false] ∧
    ∃u,seen p x j (f x::u) ∧
      ∀b : Bool,(∃y,line source y j=b::u) ∧
        ∀y,line source y j=b::u → ((∃k,line source y k=[]) ↔ b=true) := by
  obtain ⟨a,h⟩ := Junction.counterfactual g f x
  have b : active (task q f) x (control q f x.length) := before _ _ (Nat.le_succ _)
  exact ⟨decision q f x,_,read _ _ b a,h⟩

theorem finite (p : Test) (x : Word) :
    Weft.Deadline.answer (encoding p) x=true ↔ p.accept x=true := by
  have h : Weft.Deadline.Installed ((encoding p).row x) :=
    ⟨rig p x,date p x 0,Nat.le_of_lt (Nat.lt_trans (early p x) (Copper.GuardTrack.after _)),
      (installed _ _).trans (origin _ _)⟩
  rw [Weft.Deadline.physical h,installed,detector]

theorem machine :
    let p := task q f
    let r := (encoding p).row x
    let s := CTS.initial source (seed q f x)
    simulation.Rel s r ∧
    (Watched.alarm.eventually r ↔ Halts CTS.next CTS.halted s) ∧
    (Watched.alarm.eventually r ↔ f x=true) ∧
    (Weft.Deadline.answer (encoding p) x=true ↔ f x=true) ∧
    (f x=true → ∃i,launch p x<i ∧ time p x (launch p x)<time p x i ∧
      seen p x i [] ∧ (∀ j,j<i → ¬seen p x j []) ∧
      time p x i<(rig p x).opening-date p x 0 ∧
      (rig p x).opening-date p x 0<crossing p x ∧ crossing p x<triggerAt p x ∧
      triggerAt p x<due p x ∧ Watched.Control.First r (due p x)) ∧
    (f x=false → (∀t,¬Watched.alarm.fires (run r t)) ∧
      ∀k,phase (restart q f x+k)=phase (q.destination.length+k) ∧
        seen p x (restart q f x+k) (line source q.destination (q.destination.length+k))) := by
  dsimp only
  rw [installed]
  let p := task q f
  refine ⟨begins p x,sound p x,detector p x,finite p x,finalQueue p x,?_⟩
  intro e
  refine ⟨quiet p x e,?_⟩
  intro k
  obtain ⟨a,b⟩ := continued q f x e k
  exact ⟨a,read _ _ (forever p x e _) b⟩


end Rule30.ForwardLoom.Bobbin.Hinge
