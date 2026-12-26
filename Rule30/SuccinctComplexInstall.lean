import Rule30.SuccinctComplexSheet
import Rule30.ComplexityBinaryRow
import Rule30.SuccinctSeed

/-!
Overlay two self-delimiting word codes site by site, with a common
eastern boundary at site zero. The two tails are blank. For the
specific sheets, the resulting ordinary orbit executes the enabled
records and tests their product at an input-independent location.
-/
namespace Rule30.Succinct.Complex.Sheet
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Complexity Complexity.Packed Complexity.Packed.Binary
open Charge.Check.Compact (flatSize)
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option Elab.async false
attribute [local irreducible] Rule30.run Finger.board field

theorem tapeSize (v : List Bool) : (tape v).length=36+9586*v.length := by
  rw [tape,List.length_append,base_size,flatSize _ _ (field_size true)]

theorem elem (b : Bool) (r : Nat) (l : r<9586) :
    (field true b)[r]?=some (if r=6555 then b else
      Switch.load (Finger.block false) Switch.zero r) := by
  rw [field,List.getElem?_ofFn,dif_pos l]
  simp only [Bool.true_and]

theorem atField (v : List Bool) (p r : Nat) (l : p<v.length) (e : r<9586) :
    (v.flatMap (field true))[9586*p+r]?=(field true v[p])[r]? := by
  induction v generalizing p with
  | nil => simp at l
  | cons b v ih =>
    rw [List.flatMap_cons]
    cases p with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,List.getElem?_append_left (by rwa [field_size])]
      rfl
    | succ p =>
      rw [List.getElem?_append_right (by rw [field_size];omega),field_size,
        show 9586*(p+1)+r-9586=9586*p+r by omega,ih _ (by simp at l;exact l)]
      rfl

theorem atTape (v : List Bool) (j : Nat) (l : j<(tape v).length) :
    (tape v)[j]?=some (Finger.board v (-↑j)) := by
  rw [tapeSize] at l
  rw [tape]
  by_cases h : j<36
  · rw [List.getElem?_append_left (by rwa [base_size]),Finger.header_fixed v _ (by omega),
      base,List.getElem?_ofFn,dif_pos h]
    simp only [Bool.true_and]
  let p := (j-36)/9586
  let r := (j-36)%9586
  have a : p<v.length := by unfold p;omega
  have b : r<9586 := by unfold r;omega
  have g := Patch.inField v p r a b
  rw [show 36+9586*p+r=j by unfold p r;omega] at g
  rw [List.getElem?_append_right (by rw [base_size];omega),base_size,
    show j-36=9586*p+r by unfold p r;omega,atField _ _ _ a b,elem _ _ b,g]

def overlay (u v : Word) : Seed :=
  ⟨1-↑u.width,.lit (List.zipWith (· || ·) u.expand v.expand)⟩

def board (u v : Word) := (overlay u v).row blank blank

theorem exactRow (u v : Word) (h : u.width=v.width) :
    board (sheet true u) (sheet false v)=
      Finger.board (commands (u.expand.zip v.expand) ++ [false]) := by
  let w := commands (u.expand.zip v.expand) ++ [false]
  have e : (sheet true u).width=(tape w).length := by
    rw [width,tapeSize]
    unfold w span
    rw [List.length_append,total,List.length_zip,Word.length,Word.length,h,Nat.min_self,
      List.length_singleton]
    omega
  have a := merge (· || ·) (by decide) (by decide) u v h
  change _=(tape w).reverse at a
  funext z
  change board _ _ z=Finger.board w z
  simp only [board,overlay,Seed.row,e,a,Word.width,List.length_reverse,blank_read]
  split
  · exact (Finger.outside _ _ (by rw [tapeSize] at *;omega)).symm
  split
  next l =>
    rw [Word.bit,Word.lookup,List.getElem?_reverse l,
      show (tape w).length-1-(z-(1-↑(tape w).length)).toNat=(-z).toNat by omega,
      atTape _ _ (by omega),show -↑(-z).toNat=z by omega]
    rfl
  exact (Finger.outside _ _ (by omega)).symm

def tick (n : Nat) := Binary.clock (10*n)
def site (n : Nat) : Int := -23-2806*↑(10*n+1:Nat)
def stream (u v : Word) := active (u.expand.zip v.expand)

theorem result (u v : Word) (h : u.width=v.width)
    {w : List Balanced.Op} {b : Bool} (a : stream u v=letters w) (g : Holds w b) :
    run (board (sheet true u) (sheet false v)) (tick u.width) (site u.width)=b := by
  have r := answer (v:=u.expand.zip v.expand) a g
  rw [Binary.raw,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero,Finger.point,
    Finger.ticks,List.length_append,List.length_singleton,total,List.length_zip,
    Word.length,Word.length,h,Nat.min_self] at r
  rw [exactRow u v h,tick,site,h,
    show (-23:Int)-2806*↑(10*v.width+1:Nat)=
      ↑(12+6780*(10*v.width+1):Nat)-↑(35+9586*(10*v.width+1):Nat) by omega]
  exact r

def code (u v : Word) := u.code++v.code
def machine : Loader where
  left := blank
  right := blank
  compile xs :=
    match Word.parse xs.length xs with
    | some (u,z) =>
      match Word.decode z with
      | some v => overlay u v
      | none => ⟨0,.lit []⟩
    | none => ⟨0,.lit []⟩

theorem loaded (u v : Word) : machine.explicit.row (code u v)=board u v := by
  rw [←Loader.equal,Loader.install]
  simp only [machine,code,Word.parse_ok u v.code (u.code++v.code).length (by simp),Word.roundtrip]
  rfl

theorem linear (u v : Word) :
    (code (sheet true u) (sheet false v)).length≤287580*(u.code.length+v.code.length)+19360 := by
  rw [code,List.length_append]
  have a := cost true u
  have b := cost false v
  omega

end Rule30.Succinct.Complex.Sheet
