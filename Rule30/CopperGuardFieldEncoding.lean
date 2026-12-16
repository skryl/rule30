import Rule30.CopperGuardFieldTimeBound

/-!
One total encoding on finite words. The prefix only specifies
the boundary between the two independently supplied fields.
For fixed field lengths the start and size of the patch, the
hardware settings and the exterior periods are all common.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

open GuardThread (Rail)
open Queue.Tower.Sentry.Canal (wall)

def pack (x y : Word) := zeros x.length++true::(x++y)
def countLow : Word → Nat
  | [] => 0
  | true::_ => 0
  | false::v => countLow v+1
def unpack (w : Word) :=
  let n := countLow w
  let v := w.drop (n+1)
  (v.take n,v.drop n)

theorem decode (x y : Word) : unpack (pack x y)=(x,y) := by
  have a (n : Nat) (u : Word) : countLow (zeros n++true::u)=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show zeros (n+1)=false::zeros n from List.replicate_succ,
        List.cons_append,countLow,ih]
  simp only [unpack,pack,a]
  have h : (zeros x.length).length=x.length := List.length_replicate
  rw [←List.drop_drop,List.drop_left' h]
  simp

def loader (s : Word → Rail) (f : Word → Word) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := GuardCompact.floor (s w).lodge+1
  data w := (GuardCompact.encoding (s w).lodge).data (f w)

theorem loaderRow (s : Word → Rail) (f : Word → Word) (w : Word) :
    (loader s f).row w=(s w).row (f w) := rfl

theorem loaderSize (s : Word → Rail) (f : Word → Word) (w : Word) :
    (loader s f).start w=GuardCompact.floor (s w).lodge+1 ∧
    ((loader s f).data w).length=GuardCompact.patchSize (s w).lodge :=
  ⟨rfl,(GuardCompact.geometry (s w).lodge (f w)).2.2.2⟩

def family (w : Word) := rig (unpack w).1.length (unpack w).2.length
def supply (w : Word) := code (unpack w).1 (unpack w).2
def encoding := loader family supply

theorem installed (x y : Word) : encoding.row (pack x y)=row x y := by
  rw [encoding,loaderRow,family,supply,decode];rfl

theorem dimensions (x y : Word) :
    encoding.start (pack x y)=GuardCompact.floor (rig x.length y.length).lodge+1 ∧
    (encoding.data (pack x y)).length=GuardCompact.patchSize (rig x.length y.length).lodge := by
  have h := loaderSize family supply (pack x y)
  rw [family,decode] at h
  exact h

end Rule30.Copper.GuardField
