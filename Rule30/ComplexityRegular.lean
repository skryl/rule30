import Rule30.ComplexityUnsigned

/-!
A fixed regular word problem inside ordinary prediction. The positions
of the command bits come from division by a single constant. Each
source bit occurs exactly once. Neither the header nor any other input
cell depends on the sequence of visited states.
-/
namespace Rule30.Complexity.Uniform
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type} {d : Nat}

def literal (c : Bool) : Pin α := if c then .o else .z

theorem value (v : α → Bool) (c : Bool) : load v (literal c)=c := by
  cases c <;> rfl

def clock (m : Nat) := 12+6780*m

/-- Index cells from the western end of the central light cone. -/
def grid (m : Nat) (cmd : Nat → Pin α) (j : Nat) : Pin α :=
  if j<9586*m then
    let k := 9586*m-1-j
    if k%9586=6555 then cmd (k/9586)
    else literal (Switch.load (Finger.block false) Switch.zero (k%9586))
  else literal (Finger.board [] (↑j - ↑(35+9586*m:Nat)))

theorem block (v : α → Bool) (w : Plan α) (cmd : Nat → Pin α)
    (ok : ∀i (h : i<w.length),cmd i=w[i]) (j : Nat) :
    load v (grid w.length cmd j)=Finger.board (w.map (load v)) (↑j - ↑(35+9586*w.length:Nat)) := by
  unfold grid
  split
  next h =>
    let k := 9586*w.length-1-j
    let p := k/9586
    let r := k%9586
    have a : p<w.length := by unfold p k;omega
    have t : w=w.take p ++ (cmd p)::w.drop (p+1) := by
      rw [ok p a,←List.drop_eq_getElem_cons a,List.take_append_drop]
    have e : w.map (load v) = (w.take p).map (load v) ++
        (load v (cmd p))::(w.drop (p+1)).map (load v) := by
      rw [←List.map_cons,←List.map_append,←t]
    have q : ((w.take p).map (load v)).length=p := by
      rw [List.length_map,List.length_take,Nat.min_eq_left (by omega)]
    have g : (↑j - ↑(35+9586*w.length:Nat):Int)=
        -↑(36+9586*((w.take p).map (load v)).length+r:Nat) := by
      rw [q]
      unfold r p k
      omega
    rw [e,g,Finger.segment _ _ _ _ (by unfold r;omega)]
    change load v (if r=6555 then cmd p else literal _) = _
    split <;> simp [value,r,k]
  next h =>
    rw [value,Finger.header_fixed (w.map _) _ (by omega)]

theorem regular (v : α → Bool) (w : Plan α) (cmd : Nat → Pin α)
    (ok : ∀i (h : i<w.length),cmd i=w[i]) :
    Balanced.predict (clock w.length) (fun j=>load v (grid w.length cmd j.val))=
      decide (execute v w 2=2) := by
  have e := Finger.physical (w.map (load v))
  rw [Finger.point,Finger.ticks,List.length_map] at e
  have h : Rule30.run (start w v) (clock w.length) 0=decide (execute v w 2=2) := by
    rw [start,HiddenTile.Fir.view_run,HiddenTile.Fir.view,Int.add_zero]
    exact e
  rw [←h,Balanced.predict]
  apply light_cone
  intro z l r
  rw [Balanced.pad,dif_pos (by omega),block v w cmd ok,start,HiddenTile.Fir.view]
  congr 1
  change ((↑(z+↑(clock w.length)).toNat:Int)-↑(35+9586*w.length:Nat))=site w+z
  unfold site tick
  unfold clock at *
  omega

theorem port (m i : Nat) (k : Nat → Pin α) (h : i<m) :
    grid m k (3030+9586*(m-i-1))=k i := by
  rw [grid,if_pos (by omega)]
  dsimp
  rw [if_pos (by omega),show (9586*m-1-(3030+9586*(m-i-1)))/9586=i by omega]

end Rule30.Complexity.Uniform
