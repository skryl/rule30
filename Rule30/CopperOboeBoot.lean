import Rule30.CopperOboeEntry

/-! A finite chain of increments restores the second counter before the supplied entry label. The restored execution contains the whole original trajectory. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def push (p : Entry) : Entry where
  size := p.size+1
  pc := 0
  code := Fin.cases (.incY p.pc.succ) fun i => liftCode Fin.succ (p.code i)

def boot (p : Entry) : Nat → Entry
  | 0 => p
  | d+1 => push (boot p d)

def embed (p : Entry) : (d : Nat) → Fin p.size → Fin (boot p d).size
  | 0 => id
  | d+1 => fun i => (embed p d i).succ

theorem translates (p : Entry) (d : Nat) : carries p.code (boot p d).code (embed p d) := by
  induction d with
  | zero =>
    intro i
    change p.code i=liftCode id (p.code i)
    cases p.code i <;> rfl
  | succ d ih =>
    intro i
    change liftCode Fin.succ ((boot p d).code (embed p d i))=liftCode (embed p (d+1)) (p.code i)
    rw [ih i]
    cases p.code i <;> rfl

theorem enters (p : Entry) (d x y : Nat) :
    iterateSource (Two.step (boot p d).code) ((boot p d).start x y) d=
      lift (embed p d) (p.start x (y+d)) := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    let r := boot p d
    have h : carries r.code (push r).code Fin.succ := fun _ => rfl
    change iterateSource (Two.step (push r).code) (lift Fin.succ (r.start x (y+1))) d=_
    rw [trajectory h,show y+(d+1)=y+1+d by omega]
    exact congrArg (lift Fin.succ) (ih (y+1))

theorem boots (p : Entry) (d x y : Nat) :
    runs (boot p d).code ((boot p d).start x y) ↔ runs p.code (p.start x (y+d)) := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    let r := boot p d
    have h : carries r.code (push r).code Fin.succ := fun _ => rfl
    have e : ¬Two.stopped (push r).code ((push r).start x y) := by
      change Two.Instr.incY r.pc.succ ≠ .halt
      intro z;contradiction
    change runs (push r).code ((push r).start x y) ↔ _
    rw [restart _ e]
    change runs (push r).code (lift Fin.succ (r.start x (y+1))) ↔ _
    rw [transfer h,show y+(d+1)=y+1+d by omega]
    exact ih (y+1)

end Rule30.Copper.Oboe
