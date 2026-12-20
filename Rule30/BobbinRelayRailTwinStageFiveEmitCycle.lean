import Rule30.BobbinRelayRailTwinStageFiveEmit
import Rule30.BobbinRelayRailTwinStageCycle

/-!
A single fixed program returns the register and writes its fresh
operand repeatedly, with twenty-two ticks between consecutive writes.
The same periodic exterior works for every initial register value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Emit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

theorem localLoad {x y : Tape} {n : Nat} (h : ∀i<n,x i=y i) :
    ∀i<n+1,load x i=load y i := by
  have t := Zero.Cycle.undo h (digits "21212121")
  have e := Zero.Cycle.undo (Flip.Reset.joinLocal t (Nat.testBit 0x2b8) 11) past
  exact fun i hi => Flip.Reset.joinLocal e bits.testBit 22 i (by omega)

def finite : Nat → Tape
  | 0 => fun _ => false
  | i+1 => load (finite i)

def stock : Tape := fun i => finite (i+1) i

theorem stable (d m i : Nat) (l : i<d) (h : d≤m) : finite d i=finite m i := by
  induction d generalizing m i with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m => exact localLoad (n:=d) (fun r hr => ih _ _ hr (by omega)) _ l

theorem expose : stock=load stock := by
  funext i
  change finite (i+1) i=_
  exact localLoad (n:=i) (fun r hr => (stable (r+1) i r (by omega) hr).symm) i (by omega)

def initial (a : State) := Rec.concat (Nat.testBit 0) 2 (Rec.concat (code a).testBit 4 stock)
def stateAt (a : State) : Nat → State
  | 0 => a
  | j+1 => next (stateAt a j)

theorem entry (a : State) : Holds (initial a) 2 a ∧ drop (initial a) 6=stock := by
  have h : drop (initial a) 2=Rec.concat (code a).testBit 4 stock := Rec.tail _ _ _
  exact Stage.unpack h

theorem loop {x : Tape} {n : Nat} {a : State} (hn : 2≤n)
    (h : Holds x n a) (d : drop x (n+4)=stock) (j : Nat) :
    Holds (steps x (22*j)) (n+33*j) (stateAt a j) ∧
    drop (steps x (22*j)) (n+33*j+4)=stock := by
  induction j with
  | zero => exact ⟨h,d⟩
  | succ j ih =>
    have e := step (by omega) ih.1 (ih.2.trans expose)
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,stateAt]
    exact e

theorem common :
    ∃m p,0<p ∧ m+p≤2^83+6 ∧ ∀a,Repeats (initial a) m p := by
  have h := (entry 0).2
  have w := (loop (by decide) (entry 0).1 h 1).2
  have d : drop (steps (initial 0) 22) (6+33)=drop (steps (initial 0) 0) 6 := w.trans h.symm
  obtain ⟨m,p,hp,u,r⟩ := Renew.periodic (by decide) (by decide) d
  refine ⟨m+6,p,hp,by omega,?_⟩
  intro a i hi
  have e (l : Nat) (le : 6≤l) : initial a l=initial 0 l := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact congrFun ((entry a).2.trans h.symm) k
  rw [e i (by omega),e (i+p) (by omega),r i (by omega)]

def time (j : Nat) := 22*j+14
def ray (j : Nat) := 2+33*j+25
def site (j : Nat) : Int := ↑(time j)-↑(ray j)

theorem contact (a : State) (j : Nat) :
    let x := steps (initial a) (time j)
    Holds x (2+33*j+21) (payload (stateAt a j)) ∧
    x (ray j)=out (stateAt a j) ∧ drop x (ray j+1)=branchRest stock := by
  obtain ⟨u,t⟩ := loop (by decide) (entry a).1 (entry a).2 j
  dsimp only
  rw [time,steps_add]
  exact emit (by omega) u (t.trans expose)

theorem signal (a : State) (j : Nat) :
    Rule30.run (row (initial a)) (time j) (site j)=out (stateAt a j) := by
  have h := (contact a j).2.1
  rw [←run_eq] at h
  simpa only [atTime,Cascade.frame,Int.zero_add,site] using h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Emit
