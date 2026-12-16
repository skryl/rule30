import Rule30.DoubleTapePentRadixOpcodeWord

/-! As soon as the writer finishes, the left side of the frame is
the entire installed program for the new command. A one-cell edit
can substitute the other command before it executes. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode
open Routing.Op (LeftEq readied)
open Hub (first replace)
open Recurrent (frame)
open Fir (view)
open Rule30.Packet (Has)
open Ivy.Bud (Stored)

def terminal (y : Row) := batch trail y
def bodyTape (y : Row) := base (terminal y)
def block (y : Row) := batch lead (bodyTape y)
def Prepared (x y : Row) (i : Value) := Stored x (bodyTape y) (startWidth i) (startWord i)

structure Active (x y : Row) (i : Value) : Prop where
  native : x (-1)=first i
  code : ∀b, LeftEq (replace x (-1) b) (batch (key b::trail) y)
  word : Has x 0 (span i) (shell i)

set_option maxRecDepth 9000

variable {x y : Row} {i : Value}

theorem prepare (g : Held x (block y) (source i)) : Prepared (frame x 18) y i :=
  route (y:=bodyTape y) spins.1 g (pre i)

theorem Prepared.active (g : Prepared x y i) : Active (edge x) y i := by
  have p : Has x (-20) 20 91016 :=
    (readied writer_safe (y:=body (terminal y)) g.base).1
  have h := Stride.sound (p.append g.word) (emit i).2
  rw [(emit i).1] at h
  obtain ⟨b,w⟩ := h.split
  refine ⟨?_,fun v => restored (y:=terminal y) g.base v,?_⟩
  · have e := b 0 (by decide)
    change (first i).toNat.testBit 0=run x 13 (-7) at e
    rw [show (first i).toNat.testBit 0=first i by cases first i <;> rfl] at e
    exact e.symm
  intro j l
  rw [w _ l,edge,view]
  congr 1
  omega

theorem Active.natural (g : Active x y i) : replace x (-1) (first i)=x := by
  funext j
  rw [replace,←g.native]
  split
  · rename_i h
    rw [h]
  rfl

theorem Active.installed (g : Active x y i) :
    LeftEq x (batch (key (first i)::trail) y) := by
  have h := g.code (first i)
  rwa [g.natural] at h

theorem Active.command (g : Active x y i) : (Holly.command (key (first i))).Present x :=
  (readied (shielded (key_safe (first i))) (y:=terminal y) g.installed).1

theorem Active.execute (g : Active x y i) (b : Bool) :
    Held (frame (replace x (-1) b) 6) y (dest (action i b)) := by
  have h : Has (replace x (-1) b) 0 (span i) (shell i) := by
    intro j l
    rw [g.word _ l,replace,if_neg (by omega)]
  have q : (key b::trail).all guard=true := by
    rw [List.all_cons,key_safe,spins.2]
    rfl
  exact route q ⟨g.code b,h⟩ (post i b)

theorem Active.returns (g : Active x y i) : Held (frame x 6) y (dest i) := by
  have h := g.execute (first i)
  rwa [g.natural,action_first] at h

theorem blockPath : Path 25 source dest block := by
  constructor
  · intro x y j l h
    apply batchSame lead spins.1 l
    intro u a b
    change j+19*↑(18:Nat)≤u at a
    apply base_same b
    intro k d e
    apply batchSame trail spins.2 e
    intro z v w
    change k+19*↑(5:Nat)≤z at v
    exact h z (by omega) w
  · intro x y i h
    have a := (prepare (y:=y) h).active.returns
    have e : frame (edge (frame x 18)) 6=frame x 25 := by
      have w (z : Row) : edge z=frame z 1 := by
        funext j
        rw [edge,view,frame]
        congr 1 <;> omega
      rw [w,←Recurrent.frame_add,←Recurrent.frame_add]
    rwa [e] at a
  intro x y z i r j t g h l e
  by_cases p : t<13*18
  · exact sameWest g.base h.base (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 13*18≤t by omega)
  rw [Home.resume,Home.resume z]
  exact sameWest (prepare (y:=y) g).base (prepare (y:=y) h).base (by omega)

end Rule30.HiddenTile.Holly.Home.Radix.Opcode
