import Rule30.PentaTollSwiftWakeReachSwitch

/-!
Starting the clock in its other phase makes the gate compute its
own enable. Three literal bits supply a two-bit counter and one
control. The first update XORs the control with the nonzero test.
That generated value selects a recurring three-cell alarm or silence.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
set_option Elab.async false
set_option maxHeartbeats 2100000

def board (a b c : Bool) (w : List Bool) : Row := fun i =>
  if i=1 ∨ i=2 then true else row (a::b::c::w) i
def count (a b : Bool) := a.toNat+2*b.toNat
def index (a b : Bool) := 2*count a b+1
def latch (a b c : Bool) := c ^^ (a || b)
def Ready (x : Row) (a b c : Bool) :=
  x 3=true ∧ Clear x 3 ∧ cells x=(c,b,a,true,true)
def beat (a b : Bool) (t : Nat) := (index a b+t)%8<2

variable {x : Row} {a b c : Bool}

theorem ready (a b c : Bool) (w : List Bool) : Ready (board a b c w) a b c :=
  ⟨rfl,fun i l => by rw [board,if_neg (by omega)];exact finite _ _ (.inr l),rfl⟩

theorem payload (a b c : Bool) (w : List Bool) (i : Nat) :
    board a b c w (-↑(i+3:Nat))=w[i]?.getD false := by
  rw [board,if_neg (by omega),row,if_pos (by omega),Int.neg_neg,Int.toNat_ofNat]
  simp

theorem clear (a b c : Bool) (w : List Bool) (i : Int)
    (l : i≤ -↑(w.length+3:Nat) ∨ 3<i) : board a b c w i=false := by
  rw [board,if_neg (by omega)]
  exact finite _ _ (by simp;omega)

theorem nonzero (a b c : Bool) :
    latch a b c=(c ^^ decide (count a b≠0)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem loaded (a b c : Bool) :
    state (latch a b c) (index a b)=(c,b,a,true,true) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem Ready.state (h : Ready x a b c) (t : Nat) :
    cells (Ruler.frame x t)=Reach.state (latch a b c) (index a b+t) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero,loaded];exact h.2.2
  | succ t ih =>
    have v : Ruler.frame x t 3=true :=
      (Rotor.Front.Pair.Compass.Pulse.dark h.2.1 t).1.trans h.1
    rw [←Nat.add_assoc,Reach.state,←ih,cells,cells,step,step,step,step,step]
    simp only [show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
      show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,Int.zero_add,
      show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,show (2:Int)+1=3 by decide,
      v,update,Bool.or_true,Bool.true_or,Bool.xor_true]

theorem Ready.alarm (h : Ready x a b c) (t : Nat) :
    Alarm (run x t) (↑t) ↔ latch a b c=false ∧ beat a b t := by
  have g := test (latch a b c) (index a b+t)
  rw [←h.state t,zero,cells] at g
  change (Ruler.frame x t (-2)=false ∧ Ruler.frame x t (-1)=false ∧
    Ruler.frame x t 0=false) ↔ _ at g
  rw [Ruler.frame,Ruler.frame,Ruler.frame,show (-2:Int)+↑t=↑t-2 by omega,
    show (-1:Int)+↑t=↑t-1 by omega,Int.zero_add] at g
  exact g

theorem Ready.first (h : Ready x a b c) :
    Ruler.frame x 1 (-2)=latch a b c ∧ Ruler.frame x 1 (-1)=(!b) ∧
    Ruler.frame x 1 0=(!a) ∧ Mark (Ruler.frame x 1) := by
  have g := h.2.2
  simp only [cells,Prod.mk.injEq] at g
  have z := Rotor.Front.Pair.Compass.Pulse.dark h.2.1 1
  refine ⟨?_,?_,?_,?_,?_,z.1.trans h.1,z.2⟩ <;>
    simp only [once,show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
      show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,Int.zero_add,
      show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,show (2:Int)+1=3 by decide,
      h.1,g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2,latch,Bool.or_true,
      Bool.true_or,Bool.xor_true,Bool.not_true,Bool.or_comm b a]

theorem Ready.generated (h : Ready x a b c) :
    run x 1 (-1)=latch a b c ∧ run x 1 0=(!b) ∧ run x 1 1=(!a) := by
  obtain ⟨u,v,z,_⟩ := h.first
  simp only [Ruler.frame,show (-2:Int)+↑(1:Nat)= -1 by decide,
    show (-1:Int)+↑(1:Nat)=0 by decide,Int.zero_add] at u v z
  exact ⟨u,v,z⟩

theorem Ready.immediate (h : Ready x a b c) :
    run (flip (run x 1) (-1)) 2 (-1)≠run x 3 (-1) ↔ count a b<3 := by
  obtain ⟨u,v,z⟩ := h.generated
  rw [show 3=1+2 by decide,run_add,exactTest,sent,show (-1:Int)+1=0 by decide,
    show (-1:Int)+2=1 by decide,u,v,z]
  cases a <;> cases b <;> cases c <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Reach.Probe
