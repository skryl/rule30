import Rule30.TrackChimeFabricPlane

/-! A nearest-neighbor product cellular automaton. The binary
projection is exactly Rule 30 on every input. The other projection
contains the controller and the alarm. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 400000

structure Cell (p : CTS.Program) where
  raw : Bool
  aux : Layer p
  back : Bool

instance (p : CTS.Program) : Small (Cell p) := by
  refine onto (fun z : Bool × Layer p × Bool => Cell.mk z.1 z.2.1 z.2.2) ?_
  intro a
  exact ⟨(a.raw,a.aux,a.back),rfl⟩

variable (p : CTS.Program)

def rule (l a r : Cell p) : Cell p :=
  let b := Rule30.localRule l.raw a.raw r.raw
  let y := update p l.aux a.aux b
  ⟨b,y,trigger y || r.back⟩

def orbit (z : Int → Cell p) : Nat → Int → Cell p
  | 0 => z
  | t+1 => fun x => rule p (orbit z t (x-1)) (orbit z t x) (orbit z t (x+1))

theorem binary (z : Int → Cell p) (t : Nat) (x : Int) :
    (orbit p z t x).raw=run (fun j => (z j).raw) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [orbit,rule,run,Rule30.step,ih]

theorem finite : ∃xs : List (Cell p),∀a,a ∈ xs := Small.cover

variable (w : Word)
def seed (x : Int) : Cell p :=
  ⟨Cone.row p w x,layer p w 0 x,trigger (layer p w 0 x)⟩

def field := orbit p (seed p w)

theorem raw (t : Nat) (x : Int) : (field p w t x).raw=run (Cone.row p w) t x :=
  binary p (seed p w) t x

theorem surface (t : Nat) (x : Int) : (field p w t x).aux=layer p w t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change update p (field p w t (x-1)).aux (field p w t x).aux (field p w (t+1) x).raw=_
    rw [ih,ih,raw,localRule]

theorem arrives (t x : Nat) : (field p w t x).back=Divider.echo p w t x := by
  induction t generalizing x with
  | zero => exact launch p w 0 x
  | succ t ih =>
    change (trigger (field p w (t+1) x).aux || (field p w t (↑x+1)).back)=_
    rw [surface,launch,←Int.natCast_succ,ih,Divider.echo]

theorem observed (t : Nat) :
    (field p w t 0).back=true ↔
      ∃i,t=Divider.receipt p w i ∧ HiddenTile.Ivy.Fifo.line p w i=[] := by
  rw [←Int.natCast_zero,arrives,Divider.observed]

theorem terminal :
    (∃t,(field p w t 0).back=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  apply Iff.trans _ (Divider.terminal p w)
  exact exists_congr fun t => by rw [←Int.natCast_zero,arrives]

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,(field Penta.Fixed.source (Penta.Fixed.input q s) t 0).back=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (terminal _ _).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ (field Penta.Fixed.source (Penta.Fixed.input q s) t 0).back=true) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Divider.skipped q s cut)
  exact exists_congr fun t => and_congr_right fun _ => by rw [←Int.natCast_zero,arrives]

end Rule30.TrackChime.Fabric
