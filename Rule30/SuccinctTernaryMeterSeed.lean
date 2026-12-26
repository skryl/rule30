import Rule30.SuccinctTernaryMeterRead
/-!
Independent compact inputs and fixed periodic backgrounds. The
blank record is the western period. There is no preparation time or
run length in a seed. An individual site can be indexed directly
from the three compressed words without expanding any of them.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter

def spanOf (u v w : Word) := 36+195134*Ternary.count u v w
def origin (u v w : Word) : Int := 1-↑(spanOf u v w)

def wallBit (i : Nat) := Switch.load (group (triple false false false)) Switch.zero i
def wall := ring 195134 wallBit (by decide)

def seed (u v w : Word) : Seed :=
  ⟨origin u v w,.lit (List.ofFn (fun i : Fin (spanOf u v w) =>
    start (streams u v w) (origin u v w+↑i.val)))⟩

theorem direct (s : Stream) (i : Nat) :
    start s (-36-↑i)=launch s i := by
  rw [start,RingScan.row,if_neg (by omega),source,Rec.concat,if_neg (by omega),
    show (-(-36-↑i:Int)).toNat-36=i by omega]

theorem right (s : Stream) (p : Int) (h : 0<p) : start s p=false := by
  rw [start,RingScan.row,if_pos h]

theorem left (u v w : Word) (p : Int) (h : p<origin u v w) :
    start (streams u v w) p=wall.read (origin u v w-p-1).toNat := by
  have a := direct (streams u v w) (-36-p).toNat
  unfold origin spanOf at *
  rw [show (-36:Int)-↑(-36-p).toNat=p by omega, launch, outside _ _ _ _ (by omega)] at a
  rw [a,wall,atRing,wallBit]
  congr 1
  omega

theorem exactRow (u v w : Word) : (seed u v w).row wall blank=start (streams u v w) := by
  funext p
  have a : (seed u v w).start=origin u v w := rfl
  have b : (seed u v w).body.width=spanOf u v w := List.length_ofFn
  rw [Seed.row,a]
  split
  next l => exact (left u v w p l).symm
  simp only [b]
  split
  next l =>
    have d : origin u v w+↑(p-origin u v w).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,d]
  rw [blank_read,right _ _ (by unfold origin at *;omega)]

def machine : Loader where
  left := wall
  right := blank
  compile z :=
    match Word.parse z.length z with
    | none => ⟨0,.lit []⟩
    | some (u,r) =>
      match Word.parse r.length r with
      | none => ⟨0,.lit []⟩
      | some (v,t) =>
        match Word.parse t.length t with
        | none => ⟨0,.lit []⟩
        | some (w,_) => seed u v w

theorem installedRow (u v w : Word) :
    machine.explicit.row (encode u v w)=start (streams u v w) := by
  have e : Word.parse w.code.length w.code=some (w,[]) := by
    simpa using Word.parse_ok w [] w.code.length (Nat.le_refl _)
  rw [←Loader.equal,Loader.install]
  simp only [machine,encode,Word.parse_ok u (v.code++w.code)
    (u.code++(v.code++w.code)).length (by simp),
    Word.parse_ok v w.code (v.code++w.code).length (by simp),e]
  exact exactRow _ _ _

def row (u v w : Word) := machine.explicit.row (encode u v w)

end Meter
end Rule30.Succinct.Ternary
