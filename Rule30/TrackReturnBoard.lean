import Rule30.TrackReturnTime

/-! Physical placement with one literal 96-bit header.
The origin, stride, rank and placement are common to each batch. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


open Queue.Flare.Focus.Path (elapsed state live)
open Solo.Gate (port)
variable {h : Nat} (v : Batch h) (b : Bool) (m n : Nat)

def Batch.computer :=
  Landing.machine table (Weave.input (v.word b)) 0 (pin h) (v.wait m) n

def Batch.capture := Landing.ticks table (v.wait m)
def Batch.early := Landing.ticks table (duration h (v.word b))

theorem Batch.loaded : (v.computer b m n).Loaded table :=
  Landing.header ..

theorem Batch.speed : (v.computer b m n).P=origin.P := rfl

theorem Batch.at (d : Nat) :
    let c := v.computer b m n
    run c.x (Landing.ticks table d) (c.tap (pin h)+↑(Landing.ticks table d))=
      origin.row (v.epoch b+d) (origin.tap (pin h)) := by
  have f := Landing.atRank table (Weave.input (v.word b)) 0 (pin h) (v.wait m) n (Nat.le_refl _) d
  dsimp only at f
  rw [Landing.origin,Queue.Flare.Focus.aged,Queue.Flare.Focus.location,Nat.zero_add] at f
  exact f

theorem Batch.whereAt :
    (v.computer b m n).tap (pin h)+↑(v.capture m)=port (v.capture m) n :=
  Landing.placed ..

theorem Batch.source :
    run (v.computer b m n).x (v.early b) ((v.computer b m n).tap (pin h)+↑(v.early b))=b :=
  (v.at b m n _).trans (v.probe b)

theorem Batch.late :
    run (v.computer b m n).x (v.capture m) (port (v.capture m) n)=b := by
  rw [←v.whereAt b m n]
  exact (v.at b m n _).trans (v.after b m)

theorem Batch.order : v.early b<v.capture m :=
  Nat.mul_lt_mul_of_pos_left (v.before b m) origin.positive

theorem Batch.inside :
    let c := v.computer b m n
    let steps := elapsed table (Weave.input (v.word b))
    c.P*steps (index h)<v.early b ∧ v.early b<c.P*steps (index h+1) := by
  have f := (v.allowed b).span
  exact ⟨Nat.mul_lt_mul_of_pos_left f.1 origin.positive,Nat.mul_lt_mul_of_pos_left f.2 origin.positive⟩

theorem Batch.moves (i : Nat) (l : i≤index h) :
    let c := v.computer b m n
    let s := state table (Weave.input (v.word b)) i
    let t := elapsed table (Weave.input (v.word b)) i
    c.State s t ∧ c.parse (c.row t) (3*i) s.tape=true ∧
      ∃r,0<r ∧ (∀u,c.RawMove (Queue.Fast.shape table) (c.row t) u ↔ u=r) ∧
      t+r=elapsed table (Weave.input (v.word b)) (i+1) ∧ c.State (CTS.next s) (t+r) :=
  Landing.prior table _ 0 _ _ _ i ((v.allowed b).commands i l)

theorem Batch.borders :
    (∀i<Solo.Gate.bound (v.capture m) n,
      (v.computer b m n).x i=Quick.Seven.Library.Steer.wall 0 i) ∧
    ∀i≥Landing.right table (pin h) (v.wait m) n,(v.computer b m n).x i=false :=
  Landing.borders ..

end Rule30.TrackReturn
