import Rule30.Quad.GliderChoiceSeed

/-! Two physical Choice stations per instruction. The first sets one
bit. The second copies or complements the result of its transfer.
The phase is a function only of the absolute card index modulo 23. -/
namespace Rule30.Quad.Glider.Guard
open Ruler (frame add)
open Packet Choice

inductive Op where
  | inc | dec | test | idle
  deriving DecidableEq

def Op.check : Op → Bool
  | .dec | .test => true
  | _ => false

def Op.vary : Op → Bool
  | .inc | .dec => false
  | _ => true

def Op.delta : Op → Int
  | .inc => 1
  | .dec => -1
  | _ => 0

def Op.card (o : Op) (k : Nat) : Choice.Pair :=
  if k%2=0 then (o.check,o.check) else (o.vary,!o.vary)

abbrev Program := List Op

def opcode (w : Program) (n : Nat) := w[n]?.getD .idle
def code (w : Program) : Choice.Stream := fun k => (opcode w (k/2)).card k

def left (k : Int) := road (code []) 0 k

def seed (w : Program) : Row := fun k =>
  if k<0 then road (code w) 0 k
  else if k<42 then (Table.mark false).testBit k.toNat else false

theorem start (w : Program) : Machine (seed w) 0 false (code w) := by
  constructor
  · intro i hi
    have e : Table.span false≤42 := by decide
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  apply Tape.of_road
  intro k hk
  rw [seed,if_pos hk,Int.sub_zero]

theorem outside (w : Program) (i : Nat) (e : w.length≤i) : opcode w i=.idle := by
  simp [opcode,List.getElem?_eq_none e]

theorem left_period (k : Int) (h : k<0) : left (k-426236)=left k := by
  let i := (-1-k).toNat/9266
  have step : (-1-(k-426236)).toNat/9266=i+46 := by unfold i;omega
  have eq : code [] (i+46)=code [] i := by
    simp [code,opcode,Op.card,show (i+46)%2=i%2 by omega]
  rw [left,left,road,road,step,eq,show k-426236-site 0 (i+46)=k-site 0 i by unfold site;omega]
  exact lane_eq _ _ (by unfold i;omega)

theorem tails (w : Program) (k : Int) :
    (k< -18532*↑w.length → seed w k=left k) ∧ (42≤k → seed w k=false) := by
  constructor
  · intro h
    rw [seed,if_pos (by omega),left,road,road,code,code,
      outside w _ (by omega),outside [] _ (by simp)]
  intro h
  rw [seed,if_neg (by omega),if_neg (by omega)]

/-- Each symbol has a dedicated block. Its bits do not depend on
the other instructions or on the balance reached during execution. -/
theorem local_code (w : Program) (i : Nat) (k : Int)
    (a : -18532*↑i-18532≤k) (b : k< -18532*↑i) :
    let r := (-1-k).toNat/9266
    seed w k = lane ((opcode w i).card r) (42*r) (k-site 0 r) := by
  dsimp only
  rw [seed,if_pos (by omega),road,code,show (-1-k).toNat/9266/2=i by omega,Nat.zero_add]

theorem first (w : Program) (n : Nat) :
    state (code w) false (2*n+1)=(opcode w n).check := by
  rw [state,code,show 2*n/2=n by omega,Op.card,if_pos (by omega)]
  cases state (code w) false (2*n) <;> rfl

theorem second (w : Program) (n : Nat) :
    state (code w) false (2*n+2)=((opcode w n).check ^^ (opcode w n).vary) := by
  rw [state,first,code,show (2*n+1)/2=n by omega,Op.card,if_neg (by omega)]
  cases opcode w n <;> decide

def balance (w : Program) (n : Nat) : Int := ↑(count (code w) false (2*n))-↑n

theorem initial (w : Program) : balance w 0=0 := by simp [balance,count]

theorem advance (w : Program) (n : Nat) :
    balance w (n+1)=balance w n+(opcode w n).delta := by
  rw [balance,balance,show 2*(n+1)=2*n+2 by omega,count,count,first,second]
  cases opcode w n <;> simp [Op.check,Op.vary,Op.delta] <;> omega

end Rule30.Quad.Glider.Guard
