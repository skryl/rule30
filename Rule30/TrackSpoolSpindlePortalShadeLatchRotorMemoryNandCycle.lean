import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandCount

/-!
A fixed branch repeats indefinitely on an ultimately periodic
exterior independent of its single input. In particular the same
orbit can empty and refill a prescribed positive quota forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
open Grid.Revisit.ClockRail.Machine

namespace Count.Cycle

variable {s x y : Tape} {n : Nat}

theorem burstLocal (p : Bool) (k : Nat) (h : ∀i<n,x i=y i) :
    ∀i<n,burst p k x i=burst p k y i := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := Zero.Cycle.undo ih (train pulse [] 33)
    exact fun i l => Flip.Reset.joinLocal a (Race.word p) 713 i (by omega)

theorem localLoad (q : Choice) (h : ∀i<n,x i=y i) :
    ∀i<n+1,q.load x i=q.load y i := by
  have t := burstLocal false q.high (burstLocal true q.low h)
  have a := Flip.Reset.joinLocal (Zero.Cycle.undo t (pulse.take 4)) Renew.Op.keep.word.testBit 19
  have b := Flip.Reset.joinLocal (Zero.Cycle.undo a (waitGate false).past)
    (waitGate false).word.testBit 22
  exact fun i l => Loop.localSlot q.enable b i (by omega)

def finite (q : Choice) : Nat → Tape
  | 0 => fun _ => false
  | r+1 => q.load (finite q r)
def tape (q : Choice) : Tape := fun i => finite q (i+1) i
def board (q : Choice) (a : Bool) := Loop.start a (tape q)

theorem stable (q : Choice) (d m i : Nat) (l : i<d) (h : d≤m) :
    finite q d i=finite q m i := by
  induction d generalizing m i with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m => exact localLoad q (n:=d) (fun r hr => ih m r hr (by omega)) i l

theorem expose (q : Choice) : tape q=q.load (tape q) := by
  funext i
  change finite q (i+1) i=_
  exact localLoad q (n:=i) (fun r hr => (stable q (r+1) i r (by omega) hr).symm) i (by omega)

def value (q : Choice) (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => q.result (value q a j)

theorem loop (q : Choice) (a : Bool) (j : Nat) :
    steps (board q a) (q.ticks*j) (2+q.width*j)=value q a j ∧
    drop (steps (board q a) (q.ticks*j)) (2+q.width*j+1)=tape q := by
  induction j with
  | zero => exact ⟨rfl,Rec.tail _ _ _⟩
  | succ j ih =>
    have h := step (n:=2+q.width*j) (by omega) (ih.2.trans (expose q))
    rw [ih.1] at h
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc 2,value]
    exact h

theorem recurring (q : Choice) (a : Bool) (j : Nat) :
    Restart.At (steps (board q a) (q.ticks*(j+1))) (2+q.width*(j+1)+1)
      (q.amount (value q a j),q.select (value q a j)) (tape q) := by
  obtain ⟨e,d⟩ := loop q a j
  have h := writeCount (n:=2+q.width*j) (by omega) (d.trans (expose q))
  rw [e] at h
  rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc 2]
  exact h

theorem exterior (q : Choice) :
    ∃m l,0<l ∧ ∀a,Repeats (board q a) m l := by
  have e := (loop q false 1).2
  rw [←(loop q false 0).2,Nat.mul_one,Nat.mul_one,show 2+q.width+1=3+q.width by omega] at e
  have p : 0<q.width := by unfold Choice.width;omega
  obtain ⟨m,l,hl,_,u⟩ := Renew.periodic (n:=3) (t:=0) (by omega) p e
  refine ⟨m+3,l,hl,?_⟩
  intro a i hi
  have b (r : Nat) (hr : 3≤r) : board q a r=board q false r := by
    rw [board,board,Loop.start,Loop.start,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]
  rw [b i (by omega),b (i+l) (by omega),u i (by omega)]

theorem alternating (k : Nat) (p : 0<k) (j : Nat) :
    let q : Choice := ⟨true,k,0⟩
    let x := board q false
    Restart.At (steps x (q.ticks*(2*j+1))) (2+q.width*(2*j+1)+1) (k,true) (tape q) ∧
    Restart.At (steps x (q.ticks*(2*j+2))) (2+q.width*(2*j+2)+1) (0,false) (tape q) := by
  let q : Choice := ⟨true,k,0⟩
  have yes : q.result false=true := bne_iff_ne.mpr (show 0≠k by omega)
  have no : q.result true=false := rfl
  have e : value q false (2*j)=false := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ,value,value,ih,yes,no]
  have r := recurring q false (2*j)
  have u := recurring q false (2*j+1)
  rw [e] at r
  rw [value,e,yes] at u
  exact ⟨r,u⟩

end Count.Cycle

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
