import Rule30.GridRevisitQuartPeriod
import Rule30.HiddenTileHollyPins

/-!
Two independent raw inputs start the recurrent register. Every other
cell on the whole line is fixed. After initialization the register
codes carry redundant bits in addition to the raw readout.
-/
namespace Rule30.Grid.Revisit.Quart.Pins
open HiddenTile
open Fir (view)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def pin (s : State) : Holly.Value := ⟨s.val,by have : s.val<4 := s.isLt;omega⟩
def select : Holly.Map := fun i => entry ⟨(Holly.Home.Direct.undo i).val%4,by omega⟩
def prepare (y : Row) := Holly.batch Holly.Home.Direct.commands (Holly.Home.turn select y)
def board (y : Row) (s : State) : Row := fun i =>
  if i<72 then prepare y (i-72)
  else if i<84 then (Holly.Home.Direct.raw (pin s)).testBit (i-72).toNat else false

variable {f : Feed} {n p : Nat}

theorem independent (y : Row) (s : State) :
    board y s 73=s.val.testBit 1 ∧ board y s 78=s.val.testBit 0 ∧
    ∀r i, i≠73 → i≠78 → board y s i=board y r i := by
  have b := Holly.Home.Direct.bits (pin s)
  refine ⟨b.2.1,b.2.2.1,?_⟩
  intro r i h k
  unfold board
  split
  · rfl
  split
  · by_cases l : i=72
    · subst i
      exact (by decide : ∀s r : State,
        (Holly.Home.Direct.raw (pin s)).testBit 0=(Holly.Home.Direct.raw (pin r)).testBit 0) s r
    let u : Fin 12 := ⟨(i-72).toNat,by omega⟩
    have e : u.val≠0 := by change (i-72).toNat≠0;omega
    have a : u.val≠1 := by change (i-72).toNat≠1;omega
    have c : u.val≠6 := by change (i-72).toNat≠6;omega
    exact (b.2.2.2 u e a c).trans ((Holly.Home.Direct.bits (pin r)).2.2.2 u e a c).symm
  rfl

set_option maxRecDepth 8000 in
private theorem input {x y : Row} {i : Holly.Value}
    (h : Ivy.Bud.Stored (view x 72) (Holly.batch Holly.Home.Direct.commands y)
      12 (Holly.Home.Direct.raw i)) :
    Holly.Packet (run x 156) y (Holly.Home.Direct.encode i) := by
  have a : Holly.Held (Recurrent.frame (view x 72) 12) y
      (Holly.entry (Holly.Home.Direct.encode i)) :=
    Holly.route Holly.Home.Direct.safe h (Holly.Home.Direct.checked i)
  have e : Recurrent.frame (view x 72) 12=run x 156 := by
    funext j
    rw [Recurrent.frame,Fir.view_run,view,show (72:Int)+(j-6*↑(12:Nat))=j by omega]
  rwa [e] at a

theorem start (y : Row) (s : State) : At (run (board y s) 69693) s y := by
  have a : Ivy.Bud.Stored (view (board y s) 72) (prepare y) 12 (Holly.Home.Direct.raw (pin s)) := by
    constructor
    · intro i hi
      rw [view,board,if_pos (by omega),show (72:Int)+i-72=i by omega]
    intro i hi
    rw [view,board,if_neg (by omega),if_pos (by omega),
      show (72+(0+(↑i:Int))-72).toNat=i by omega]
  unfold prepare at a
  have b := input a
  have h := Holly.Home.returned (y:=y) (f:=select) (i:=Holly.Home.Direct.encode (pin s)) b
  rw [←run_add,(by decide : ∀s : State,select (Holly.Home.Direct.encode (pin s))=entry s) s] at h
  exact h

def time (f : Feed) (k : Nat) := 69693+visits f 0 k
def row (f : Feed) := board (supply f 0)

theorem visit (v : Valid f) (s : State) (k : Nat) :
    At (run (row f s) (time f k)) (state f 0 s k) (supply f k) := by
  rw [row,time,run_add]
  simpa only [Nat.zero_add] using (start (supply f 0) s).after v k

theorem common (v : Valid f) (r : Repeats f n p) :
    ∃ a d, 0<d ∧ a+d≤time f (n+p)+2^(2*time f (n+p)) ∧
      ∀s, Birch.Exterior (row f s) a d ∧ ∀i,84≤i → row f s i=false := by
  have h := r.1
  have l : time f n+p≤time f (n+p) := by unfold time;have := later f n p;omega
  let t := time f (n+p)
  let b := time f n
  have g : ∀i : Int, i≤ -1-(↑t:Int) →
      right (row f 0) t i=right (row f 0) b (i+↑(t-b:Nat)) := by
    intro i hi
    have u := (visit v 0 (n+p)).1 (i+↑t) (by omega)
    have w := (visit v 0 n).1 (i+↑t) (by omega)
    rw [r.same] at u
    rw [right,right,show i+↑(t-b:Nat)+↑b=i+↑t by unfold t b;omega]
    exact u.trans w.symm
  obtain ⟨a,d,m,u,w⟩ := (determines (d:=t-b) (by unfold t b;omega)
    (t:=t) (s:=b) (by unfold t b;omega) g).repeats
  refine ⟨t+a,d,m,by unfold t at *;omega,fun s => ⟨?_,?_⟩⟩
  · intro k
    rw [show (-1:Int)-↑(t+a+k+d)= -1-↑(t+a+k)-↑d by omega]
    have z := w (-1-↑(t+a+k)) (by omega)
    rw [row,(independent _ s).2.2 0 _ (by omega) (by omega),
      (independent _ s).2.2 0 _ (by omega) (by omega)]
    exact z
  intro i hi
  rw [row,board,if_neg (by omega),if_neg (by omega)]

end Rule30.Grid.Revisit.Quart.Pins
