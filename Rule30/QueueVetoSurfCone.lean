import Rule30.QueueVetoSurfInstall

/-! A contact and the first alert depend on a fixed finite cone.
The same cone works when a diagnostic copy receives a toggle. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)
open Swell (plan expected report)

def Front (a b : Bool) (x : Row) := ∀r<440,x r=Swell.row a b r
def eastOf (x : Row) : Row := fun j => x (8+j)

theorem cone {x y : Row} {r : Int} (g : ∀j<r,x j=y j) (p : Plan)
    (t : Nat) (s : Int) (l : s+↑t<r) : path x p t s=path y p t s := by
  induction t generalizing s with
  | zero => exact g _ (by omega)
  | succ t ih =>
    rw [path,path]
    have z : step (path x p t) s=step (path y p t) s := by
      rw [step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    cases p (t+1) <;> simp [Tidepool.Watch.flip,z]

namespace Front

variable {a b : Bool} {x : Row} (h : Front a b x) (i j : Bool)
include h

theorem installed : x=Tidepool.input (eastOf x) := by
  funext r
  by_cases l : r<8
  · rw [h _ (by omega),Swell.row,Tidepool.input,Tidepool.input]
    split
    · rfl
    rfl
  rw [Tidepool.input,if_neg (by omega),if_neg l,eastOf]
  congr 1
  omega

theorem agrees (t : Nat) (l : t≤420) :
    sensor x (plan a b i j) t=Swell.column a b i j t :=
  cone h _ t 6 (by omega)

theorem first (g : expected a b i j=true) :
    First (sensor x (plan a b i j)) (report a b i) := by
  have m : report a b i≤420 := by cases a <;> cases b <;> cases i <;> decide
  have v := Swell.verify a b i j g
  apply contact v.1 v.2.1
  · intro n l
    rw [h.agrees _ _ _ (by omega)]
    exact Swell.earlier a b i j g n l
  rw [h.agrees _ _ _ m,Swell.output]
  exact v.2.2.2

theorem safe (t : Nat) :
    Guard (eastOf x) t (path x (plan a b i j) t) := by
  induction t with
  | zero =>
    rw [path]
    have z := Tidepool.guard (eastOf x)
    rwa [←h.installed] at z
  | succ t ih =>
    rw [path]
    cases e : plan a b i j (t+1) with
    | none => exact ih.advance 1
    | some k =>
      have l := Swell.far a b i j _ _ e
      exact (ih.advance 1).toggle (a:=6+↑k) (by omega)

theorem tracked {z : Nat} (q : TapeLane x z) (t : Nat) :
    TapeLane (path x (plan a b i j) t) (word z (plan a b i j) t) := by
  induction t with
  | zero => exact q
  | succ t ih =>
    rw [path,word]
    apply switched
    have f := ih.forward
    have l := (h.safe i j t).quiet 0 5 (.inl (by decide))
    change path x (plan a b i j) t 5=run (Tidepool.input (eastOf x)) t 5 at l
    have v : ∀r : Fin 11,((Tidepool.low r.val).testBit 5).toNat=
        (if r.val=0 ∨ r.val=9 then 0 else 1) := by decide
    have s : (Tidepool.drive t).toNat=Rule30.TideKernel.Cursor.drive t := v ⟨t%11,by omega⟩
    rw [l,neighborhood (Tidepool.pool _),s] at f
    exact f

end Front

end Rule30.QueueVeto.Surf
