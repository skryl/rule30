import Rule30.BobbinLogicReturnCyclerRelayRouter

/-! The decoded next state is determined by the current register
values alone. The two numbers in each cell of a readout are the
accumulator and its preserved addend. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Router
open Reel (ticks)
open Rates (mark)
set_option Elab.async false
set_option maxRecDepth 11000

abbrev Cell := Nat × Nat
def update (c : Cell) : Cell := (c.1+c.2,c.2)
def after (j : Nat) (c : Cell) : Cell := (c.1+c.2*j,c.2)

def load (b : Bool) (a : Lane) : List Cell := [(a.x,first b a),(a.z,second b a)]

theorem route (b : Bool) (a : Lane) :
    load b a = if a.west b then [(a.x,a.y),(a.z,0)] else [(a.x,0),(a.z,a.y)] := by
  unfold load first second
  cases a.west b <;> rfl

def pairs : Tape → Cell → List Cell
  | [],_ => []
  | d::v,(x,y) =>
    if d=2 then (x,y)::pairs v (0,0) else
    if d=1 then pairs v (x+1,y) else pairs v (x,y+1)

def decode (w : Tape) : List Cell :=
  match pairs w (0,0) with
  | [] => []
  | (j,_)::v => v.map fun (c : Cell) => (c.1-j,c.2)

theorem units (w : Tape) (n x y : Nat) :
    pairs (ticks 1 n++w) (x,y)=pairs w (x+n,y) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change pairs (1::(ticks 1 n++w)) (x,y)=_
    change pairs (ticks 1 n++w) (x+1,y)=_
    rw [ih,show x+1+n=x+(n+1) by omega]

theorem fenceRead (w : Tape) (j x y : Nat) :
    pairs (mark j 2 ++ w) (x,y)=(x+j,y)::pairs w (0,0) := by
  rw [mark,List.append_assoc,units]
  rfl

theorem addends (w : Tape) (j r x y : Nat) :
    pairs (gap j r++w) (x,y)=pairs w (x+r*j,y+r) := by
  induction r generalizing x y with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    rfl
  | succ r ih =>
    change pairs ((mark j 0 ++ gap j r)++w) _=_
    rw [List.append_assoc,mark,List.append_assoc,units]
    change pairs (gap j r++w) (x+j,y+1)=_
    rw [ih,Nat.succ_mul,show x+j+r*j=x+(r*j+j) by omega,
      show y+1+r=y+(r+1) by omega]

def atAge (j : Nat) (c : Cell) : Cell := (c.1+c.2*j+j,c.2)

theorem sample (b : Bool) (v : List Lane) (j : Nat) :
    pairs (lanes j b v) (0,0) = (v.flatMap (load b)).map (atAge j) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have r : Rates.block j (first b a)=gap j (first b a)++mark j 2 := rfl
    rw [lanes,units,Nat.zero_add,r,List.append_assoc,addends,Nat.zero_add,
      fenceRead,addends,Nat.zero_add,Nat.zero_add,units,fenceRead,ih,
      Nat.add_comm (second b a*j) a.z]
    rfl

theorem read (b : Bool) (v : List Lane) (j : Nat) :
    decode (bank j b v)=(v.flatMap (load b)).map (after j) := by
  rw [decode,bank,fenceRead,sample,Nat.zero_add]
  simp [List.map_map,Function.comp_def,atAge,after]

def observe (k n : Nat) (v : List Lane) (j : Nat) :=
    let w := seed k n v
    decode (Fifo.read w (stamp w (6*k+42+3*j))).ones

variable {k n : Nat} {b : Bool}

theorem allTimes (h : Hits k n b) (v : List Lane) (j : Nat) :
    observe k n v j=(v.flatMap (load b)).map (after j) := by
  rw [observe]
  rw [orbit h]
  exact read b v j

theorem again (h : Hits k n b) (v : List Lane) (j : Nat) :
    observe k n v (j+1)=(observe k n v j).map update := by
  have f : after (j+1) = update ∘ after j := by
    funext c
    simp [after,update,Nat.mul_succ,Nat.add_assoc]
  rw [allTimes h,allTimes h,List.map_map,f]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Router
