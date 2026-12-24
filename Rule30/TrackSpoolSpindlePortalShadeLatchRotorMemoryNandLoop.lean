import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandPin
import Rule30.BobbinRelayRailTwinStageRenewStock

/-!
The generated NAND output is the sole incoming data cell of the
next round. Repeating command streams have an ultimately periodic
spatial realization independent of the operand. Changing a later
command may change many initial cells during inverse preparation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
namespace Loop

abbrev Program := Nat → Bool

variable {x y : Tape} {n : Nat} {f g : Program} {a c : Bool}

theorem localSlot (c : Bool) (h : ∀i<n,x i=y i) :
    ∀i<n+286,slot c x i=slot c y i := by
  have e : ∀i<3+n,emit x i=emit y i :=
    Flip.Reset.joinLocal (Zero.Cycle.undo h (narrow false).past) _ 3
  have w : ∀i<136+(3+n),write c (emit x) i=write c (emit y) i :=
    Flip.Reset.joinLocal (Zero.Cycle.undo e stock) _ 136
  have t : ∀i<147+(136+(3+n)),slot c x i=slot c y i :=
    Flip.Reset.joinLocal (Zero.Cycle.undo w (widen false).past) _ 147
  exact fun i l => t i (by omega)

def finite (f : Program) (j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | r+1 => slot (f j) (finite f (j+1) r)

def tape (f : Program) (j : Nat) : Tape := fun i => finite f j (i/286+1) i

theorem stable (f : Program) (j r k i : Nat) (l : i<286*r) (h : r≤k) :
    finite f j r i=finite f j k i := by
  induction r generalizing j k i with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      exact localSlot (f j) (n:=286*r) (fun d p => ih (j+1) k d p (by omega))
        i (by omega)

theorem expose (f : Program) (j : Nat) : tape f j=slot (f j) (tape f (j+1)) := by
  funext i
  change finite f j (i/286+1) i=_
  exact localSlot (f j) (n:=286*(i/286)) (fun d h =>
    (stable f (j+1) (d/286+1) (i/286) d (by omega) (by omega)).symm) _ (by omega)

theorem equal {j k : Nat} (h : ∀i,f (j+i)=g (k+i)) : tape f j=tape g k := by
  have e (r : Nat) : finite f j r=finite g k r := by
    induction r generalizing j k with
    | zero => rfl
    | succ r ih =>
      rw [finite,finite,show f j=g k from h 0,ih (j:=j+1) (k:=k+1)
        (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i
  exact congrFun (e (i/286+1)) i

def value (f : Program) (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => !(value f a j && f j)

def start (a : Bool) (s : Tape) := Rec.concat (fun i => if i=2 then a else false) 3 s
def board (a : Bool) (f : Program) := start a (tape f 0)

theorem visit (l : 2≤n) (d : drop x (n+1)=tape f 0) (j : Nat) :
    steps x (180*j) (n+286*j)=value f (x n) j ∧
      drop (steps x (180*j)) (n+286*j+1)=tape f j := by
  induction j with
  | zero => exact ⟨rfl,d⟩
  | succ j ih =>
    have h := pulseAt (n:=n+286*j) (by omega) (ih.2.trans (expose f j))
    rw [ih.1] at h
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc n,value]
    exact h

theorem run (a : Bool) (f : Program) (j : Nat) :
    steps (board a f) (180*j) (2+286*j)=value f a j ∧
      drop (steps (board a f) (180*j)) (2+286*j+1)=tape f j :=
  visit (n:=2) (by decide) (Rec.tail _ _ _) j

theorem stages (a : Bool) (f : Program) (j : Nat) :
    let t := 180*j
    let n := 2+286*j
    let x := board a f
    let q := value f a j
    steps x (t+81) (n+123)=q ∧ steps x (t+81) (n+125)=(!q) ∧
    steps x (t+81) (n+151)=f j ∧ steps x (t+161) (n+256)=(q && f j) := by
  obtain ⟨p,d⟩ := run a f j
  have e := d.trans (expose f j)
  have h := pin (a:=steps (board a f) (180*j) (2+286*j)) (c:=f j)
    (s:=emit (tape f (j+1))) (arrive (by omega) e)
  have v := (product (checkpoint (by omega) e)).1
  rw [p] at h v
  dsimp only
  rw [steps_add,steps_add _ _ 161]
  exact ⟨h.1,h.2.1,h.2.2,v⟩

theorem physical (a : Bool) (f : Program) (j : Nat) :
    Rule30.run (RingScan.row (board a f)) (180*j) (-2-106*↑j)=value f a j := by
  have h := (run a f j).1
  rw [←run_eq,atTime,Cascade.frame] at h
  rwa [show (0:Int)+↑(180*j:Nat)-↑(2+286*j:Nat)= -2-106*↑j by omega] at h

theorem common (f : Program) (j k : Nat) (p : 0<k) (h : ∀i,f (j+k+i)=f (j+i)) :
    ∃m l,0<l ∧ ∀a,Repeats (board a f) m l := by
  have e := (run false f (j+k)).2
  rw [equal h,←(run false f j).2,Nat.mul_add 286,
    show 2+(286*j+286*k)+1=2+286*j+1+286*k by omega] at e
  obtain ⟨m,l,hl,_,u⟩ := Renew.periodic (by omega) (by omega) e
  refine ⟨m+3,l,hl,?_⟩
  intro a i hi
  have b (r : Nat) (hr : 3≤r) : board a f r=board false f r := by
    rw [board,board,start,start,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]
  rw [b i (by omega),b (i+l) (by omega),u i (by omega)]

end Loop

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
