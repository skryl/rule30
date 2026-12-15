import Rule30.HiddenTileHollyPlan

/-! A complete library on three readable bits. A fixed physical
deadline applies to all 8^8 maps and to every incoming value. -/
namespace Rule30.HiddenTile.Holly
open Recurrent (frame frame_add frame_zero)
open Routing.Op (LeftEq)

def operations (f : Map) := plan f 8
def write (f : Map) (y : Row) := load (operations f) y
def pack (y : Row) (i : Value) : Row :=
  fun j => if j<0 then y j else (data (entry i)).testBit j.toNat

def loadAll : List Map → Row → Row
  | [],y => y
  | f::fs,y => write f (loadAll fs y)
def eval : List Map → Value → Value
  | [],i => i
  | f::fs,i => eval fs (f i)

variable {x y : Row} {i : Value} {f : Map} {fs gs : List Map}

theorem operations.cost (f : Map) : cost (operations f)=792 := (planned f 0 (Nat.le_refl 8)).1
theorem operations.result (f : Map) (i : Value) :
    apply (operations f) (entry i)=entry (f i) := by
  rw [operations,(planned f i (Nat.le_refl 8)).2,done]

theorem Packet.run (g : Packet x (write f y) i) : Packet (frame x 792) y (f i) := by
  have e := Held.step g
  rw [operations.cost,operations.result] at e
  exact e

theorem packed (y : Row) (i : Value) : Packet (pack y i) y i := by
  constructor
  · intro j h
    exact if_pos h
  intro j _
  simp [pack,show ¬(↑j:Int)<0 by omega]

theorem execute (g : Packet x (loadAll (fs++gs) y) i) :
    Packet (frame x (792*fs.length)) (loadAll gs y) (eval fs i) := by
  induction fs generalizing x i with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact g
  | cons f fs ih =>
    rw [List.cons_append] at g
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,eval]
    exact ih (Packet.run (f:=f) (y:=loadAll (fs++gs) y) g)

theorem complete (x : Row) (f : Map) (i : Value) :
    let z := pack (write f x) i
    (z 4=i.val.testBit 2 ∧ z 6=i.val.testBit 1 ∧ z 7=i.val.testBit 0) ∧
    (run z 10296 (-4748)=(f i).val.testBit 2 ∧
     run z 10296 (-4746)=(f i).val.testBit 1 ∧
     run z 10296 (-4745)=(f i).val.testBit 0) ∧
    ∀j,j<0 → run z 10296 (j-4752)=x j := by
  dsimp only
  have g := packed (write f x) i
  have a := g.run
  refine ⟨g.cells,a.cells,?_⟩
  intro j l
  exact a.base j l

end Rule30.HiddenTile.Holly
