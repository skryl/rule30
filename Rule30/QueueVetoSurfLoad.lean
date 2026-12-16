import Rule30.QueueVetoSurfBank

/-! A compensated site writes one requested value at tick one.
Earlier ranks remain unchanged, including their physical masks. -/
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

namespace Bank

variable (u : Bank)

def correction (k : Nat) := u.raw (u.rank (6+k)+1) || u.raw (u.rank (6+k)+2)
def sample (k : Nat) := Ruler.frame u.raw 1 (u.rank (6+k))

def place (k : Nat) (v : Bool) : Bank where
  raw := fun x => if x=u.rank (6+k) then v ^^ u.correction k else u.raw x
  size := u.size+(-88-u.rank (6+k)).toNat
  left := by
    intro x h
    dsimp only
    rw [if_neg (by omega),u.left x (by omega)]
    exact same (by omega)
  top := by
    intro x h
    have g := u.free k
    rw [if_neg (by omega)]
    exact u.top x h

theorem sameRank {j k : Nat} (v : Bool) (h : j≤6+k) :
    (u.place k v).rank j=u.rank j := by
  apply ((u.place k v).edge j).unique
  apply Ruler.Logic.replicates (u.edge j)
  intro x l
  have := u.earlier h
  exact if_neg (by omega)

theorem here (k : Nat) (v : Bool) : (u.place k v).sample k=v := by
  rw [sample,u.sameRank _ (Nat.le_refl _)]
  let r := u.rank (6+k)
  change ((u.place k v).raw (r+1-1) ^^
    ((u.place k v).raw (r+1) || (u.place k v).raw (r+1+1)))=v
  have g (x : Int) (l : r<x) : (u.place k v).raw x=u.raw x :=
    if_neg (Int.ne_of_gt l)
  rw [Int.add_sub_cancel,g (r+1) (by omega),g (r+1+1) (by omega),
    show (u.place k v).raw r=(v ^^ u.correction k) from if_pos rfl,
    show r+1+1=r+2 by omega]
  change ((v ^^ u.correction k) ^^ u.correction k)=v
  simp [Bool.xor_assoc]

theorem old {j k : Nat} (v : Bool) (h : j<k) : (u.place k v).sample j=u.sample j := by
  have g := u.decrease (6+j)
  have l := u.earlier (j:=6+j+1) (k:=6+k) (by omega)
  rw [sample,u.sameRank _ (by omega)]
  exact Ruler.same (a:=u.rank (6+j)) (x:=(u.place k v).raw) (y:=u.raw)
    (fun x e => if_neg (by omega)) 1 _ (Int.le_refl _)

def write (u : Bank) (k : Nat) : Word → Bank
  | [] => u
  | c::w => (u.place k c).write (k+1) w

theorem stable {j k : Nat} (h : j<k) (w : Word) : (u.write k w).sample j=u.sample j := by
  induction w generalizing k u with
  | nil => rfl
  | cons c w ih =>
    rw [write,ih _ (by omega),old _ _ h]

theorem written {j : Nat} {v : Bool} {w : Word} (k : Nat) (h : w[j]?=some v) :
    (u.write k w).sample (k+j)=v := by
  induction w generalizing u j k with
  | nil => simp at h
  | cons c w ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [write,stable _ (by omega)]
      exact (u.here k c).trans h
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [write,show k+(j+1)=k+1+j by omega]
      exact ih _ _ h

end Bank

def install (w : Word) := Bank.start.write 0 (body w)

theorem loadedBody {w : Word} {j : Nat} {v : Bool} (h : (body w)[j]?=some v) :
    (install w).sample j=v := by
  simpa only [Nat.zero_add] using Bank.start.written 0 h

end Rule30.QueueVeto.Surf
