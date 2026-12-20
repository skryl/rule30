import Rule30.GridRevisitThreshold
import Rule30.HiddenTileHollyNineEdge

/-!
Two independent physical bits start one of four pulse timings.
The four inputs use a single 241-cell field. Before the first possible
arrival all of them give the same pair history to the western program.
-/
namespace Rule30.Grid.Revisit.Quart
open HiddenTile Holly Home
open Ruler (frame)
open Fir (view)
open Routing.Op (LeftEq)
open Buffer (idlePair)
open Threshold (Delay)

abbrev State := Fin 4

def entry (s : State) : Value := [0,3,4,5][s.val]!
def field : Nat := 0x1fb5724747294fd1ca53f47294fd1ca53f47294fd1ca53f47294fd1ca53f4
def prefixBits (s : State) := 2^241*pulse (label (entry s))+field
def branch (s : State) : Nat := [15,4,54,2][s.val]!

def check (b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,w,p => decide (b<Pace.seam.count ∧ Pace.seam.width b≤w ∧
    p%2^(Pace.seam.width b)=Pace.seam.value b)
  | n+1,t,w,p => decide (2≤w ∧ p%4=idlePair t) && check b n (t+1) (w-2) (HiddenTile.tick p)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem checked : ∀s : State,
    check (branch s) (187+17*s.val) 0 549 (prefixBits s)=true := by decide +kernel

variable {x y : Row} {s : State} {j : Int} {b n t w p : Nat}

private theorem transfer (h : Strip (frame x t) j w p) (g : check b n t w p=true) :
    (∀r, t≤r → r<t+n → Strip (frame x r) j 2 (idlePair r)) ∧
    Pace.seam.On (frame x (t+n)) j := by
  induction n generalizing t w p with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    exact ⟨fun _ l u => False.elim (by omega),b,g.1,h.trim g.2.1 g.2.2⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at g
    have z := ih h.next g.2
    rw [show t+(n+1)=t+1+n by omega]
    refine ⟨?_,z.2⟩
    intro r l u
    by_cases e : r=t
    · rw [e]
      exact h.trim g.1.1 g.1.2
    exact z.1 _ (by omega) u

def lower (y : Row) : Row := fun i =>
  if i< -241 then Restart.under idlePair (-54) 187 (view y 54) i
  else field.testBit (i+241).toNat

def send (y : Row) := Launch (lower y)

theorem read (h : Holly.Packet x y (entry s)) :
    x 4=s.val.testBit 1 ∧ x 7=s.val.testBit 0 := by
  rw [h.cells.1,h.cells.2.2]
  exact (by decide : ∀u : State,(entry u).val.testBit 2=u.val.testBit 1 ∧
    (entry u).val.testBit 0=u.val.testBit 0) s

theorem pairs (h : Holly.Packet x (send y) (entry s)) :
    (∀r, r<187+17*s.val → Strip (frame (start x) r) (-241) 2 (idlePair r)) ∧
    Pace.seam.On (frame (start x) (187+17*s.val)) (-241) := by
  obtain ⟨a,b⟩ := launch (y:=lower y) h
  have c : Strip (start x) (0-↑(241:Nat)) 241 field := by
    intro i hi
    rw [a _ (by omega),lower,if_neg (by omega),
      show (0-↑(241:Nat)+↑i+241:Int).toNat=i by omega]
  have q : Strip (frame (start x) 0) (-241) 549 (prefixBits s) := by
    rw [Ruler.origin]
    exact Pace.join c b (by decide)
  have m := transfer q (checked s)
  rw [Nat.zero_add] at m
  exact ⟨fun t => m.1 t (Nat.zero_le _),m.2⟩

theorem view_add (x : Row) (i j : Int) : view (view x i) j=view x (i+j) := by
  funext u
  rw [view,view,view,Int.add_assoc]

theorem view_frame (x : Row) (i : Int) (t : Nat) :
    view (frame x t) i=view (run x t) (i+↑t) := by
  funext u
  rw [view,view,frame]
  congr 1
  omega

theorem slide (h : Delay x j n) : Delay (view x j) 0 n := by
  constructor
  · intro t ht i hi
    rw [frameView,Int.zero_add]
    exact h.1 _ ht i hi
  obtain ⟨i,l,q⟩ := h.2
  refine ⟨i,l,?_⟩
  intro r hr
  rw [frameView,Int.zero_add]
  exact q r hr

theorem started (h : Holly.Packet x (send y) (entry s)) :
    let z := view (run x 1152) (-844)
    Delay z 0 s.val ∧ LeftEq z y := by
  have a := (launch (y:=lower y) h).1
  have p := pairs h
  have d : Delay (frame (start x) 187) (-241) s.val := by
    constructor
    · intro r l
      rw [←Ruler.add]
      have e := p.1 (187+r) (by omega)
      unfold idlePair HiddenTile.clock at *
      rwa [show (187+r)%17=r%17 by omega] at e
    rw [←Ruler.add]
    exact p.2
  have q := Restart.realized (x:=start x) (d:=187) (t:=0) (j:= -54)
    (c:=idlePair) (y:=view y 54) (by
      intro i hi
      rw [run,a _ (by omega),lower,if_pos (by omega)]) (by
      intro r hr
      rw [Nat.zero_add,show (-54:Int)-↑(187:Nat)-↑(0:Nat)= -241 by omega]
      exact p.1 _ (by omega))
  rw [Nat.zero_add] at q
  have e : view (run x 1152) (-844)=view (frame (start x) 187) (-241) := by
    rw [view_frame,start,Fir.view_run,←run_add,view_add]
    rfl
  dsimp only
  rw [e]
  refine ⟨slide d,?_⟩
  intro i l
  rw [view_frame,view,q _ (by omega),view,show (54:Int)+(-241+↑(187:Nat)+i)=i by omega]

end Rule30.Grid.Revisit.Quart
