import Rule30.QuickLibraryChainProgram
import Rule30.QuickLibraryBraidInterior

/-!
A finite compiler may start at a requested visit. The compile-time
calculation can be large. The resulting patch has exactly the same
two periodic backgrounds for all programs. Starting there needs no
further action by the compiler.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid
open Watched (pack pack_bit)
open Pulse.Deck (box boxed)

def root : Stage := ⟨0,0⟩

def base := Braid.row false (Braid.pad [])

theorem available : Levels base := levels _ _

theorem left (m : Nat) (i : Int) (lo : i+24*↑m<0) :
    moving base (12*m) i=base i := by
  induction m with
  | zero => simp
  | succ m ih =>
    let n := (-i).toNat
    have h : Braid.Strip base 0 (Braid.pad []) 0 n := (Braid.loaded false (Braid.pad []) n).strip
    have e := h.repeat (.inl rfl) (i+↑(12*m:Nat)) (12*m)
      (by unfold foot n;omega) (by omega)
    rw [moving,Nat.mul_succ,show i+↑(12*m+12:Nat)=i+↑(12*m:Nat)+12 by omega,e]
    exact ih (by omega)

def prepared (m : Nat) := moving base (root.load m)

def data (m : Nat) := List.ofFn (fun i : Fin 32 => prepared m ↑i.val)

def rail (m i : Nat) := prepared m (-1-↑i)

def extent (m : Nat) := 548*m

def seed (m : Nat) := box (rail m) (extent m) (data m)

private theorem upper (m : Nat) (i : Int) (hi : 31<i) : prepared m i=false :=
  (closed false (Braid.pad [])).ahead (root.load m) _ hi

private theorem lower (m i : Nat) : Braid.wall.read i=rail m (i+extent m) := by
  have t : root.load m=12*(16*m) := by
    simp [root,Stage.load,slot,Stage.period,span]
    omega
  rw [rail,prepared,t,left _ _ (by unfold extent;omega),base,Braid.row,Pulse.seed,
    if_pos (by omega),show (-1-(-1-↑(i+extent m:Nat):Int)).toNat=i+extent m by omega,
    Braid.rail,show (i+extent m)%274=i%274 by unfold extent;omega]
  simp only [Braid.pad,List.getElem?_nil,Option.getD_none,Braid.wall,Period.read,
    List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]

theorem encoded (m : Nat) : Braid.machine.row (seed m)=prepared m := by
  rw [Braid.machine,seed,boxed _ _ _ (lower m)]
  funext i
  rw [Pulse.seed]
  split
  · rw [rail,show (-1-↑(-1-i).toNat:Int)=i by omega]
  rw [pack_bit]
  have l : (data m).length=32 := List.length_ofFn
  by_cases e : i<32
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [data,List.getElem_ofFn,Option.getD_some,show (↑i.toNat:Int)=i by omega]
  rw [List.getElem?_eq_none (by omega),upper m i (by omega)]
  rfl

def compile (a : Bool) (operands tail : List Bool) :=
  seed (root.request base a tail 0 operands)

end Rule30.Quick.Seven.Library.Chain
