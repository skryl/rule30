import Rule30.DoubleRelayDuetPass

/-!
Open interface for station operations. Any command block with
the given lower-tape and 884-tick packet guarantees can join
the same stream. This includes the earlier direct and rewriting
jobs and the new two-cell update. As in KillPin.Mixed, the
lower tape never uses the initial label as an argument.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
open Routing.Op
open Diagonal.Packets.Spatial (determines Determined cut)
set_option Elab.async false

structure Card where
  make : Row → Row
  next : State → State
  preserve : ∀ {x y : Row} {n : Nat}, Pins x n y → Pins (make x) (7807+n) (make y)
  sent : ∀ {x y : Row} {s : State}, Down x (make y) → Mode x s →
    Job.Packet (run x 884) y (next s)

namespace Card

def use (j : Job) : Card := ⟨j.make,j.next,j.preserve,Job.sent⟩
def direct (f : State → State) := use (Job.direct f)
def dual (p : Pass) : Card := ⟨p.make,p.next,p.preserve,Pass.sent⟩

abbrev Program := Nat → Card
def build (p : Program) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)
def tape (p : Program) (i : Nat) : Row := fun j => build p i (((-j).toNat+7806)/7807) j
def input (p : Program) (s : State) : Row := fun j =>
  if j< -2 then tape p 0 (j+2) else Pent.select (Pent.seed 4) s j
def state (p : Program) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p i).next (state p s i)
def Ready (p : Program) (i : Nat) (x : Row) (s : State) := Job.Station x (tape p i) s
def Path (p : Program) (s : Nat → State) := ∀ i, (p i).next (s i)=s (i+1)
def Repeats (p : Program) (n r : Nat) := 0<r ∧ ∀ i, n≤i → p (i+r)=p i
def compile (p : Program) (n r : Nat) (initial : List Bool → State) : Encoding :=
  let t := 7807*(n+r)
  Diagonal.Packets.Spatial.encode (input p 0) (2+t) (2*t) 44 (fun w => input p (initial w))

variable {p : Program} {x : Row} {s : Nat → State} {q : State} {i k m n r : Nat}

theorem built (p : Program) (i : Nat) (hn : k≤n) (hm : k≤m) :
    Pins (build p i n) (7807*k) (build p i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build,Nat.mul_succ,Nat.add_comm (7807*k) 7807]
        exact (p i).preserve (ih (i+1) (by omega : k≤n) (by omega : k≤m))

theorem pins (p : Program) (i n : Nat) : Pins (tape p i) (7807*n) (build p i n) :=
  fun j lo hi => built p i (Nat.le_refl (((-j).toNat+7806)/7807)) (by omega) j (by omega) hi

theorem supply (p : Program) (i : Nat) :
    LeftEq (tape p i) ((p i).make (tape p (i+1))) := by
  intro j hi
  let k := ((-j).toNat+7806)/7807
  have e := pins p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans ((p i).preserve (pins p (i+1) k) j (by unfold k;omega) hi).symm

theorem start (p : Program) (q : State) : Ready p 0 (input p q) q := by
  refine ⟨?_,((seed_ready 4).select q).copy (fun _ _ => if_neg (by omega))⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem common (p : Program) (a b : State) (j : Int) (e : j< -2 ∨ 31<j) :
    input p a j=input p b j := by
  rw [input,input]
  split
  · rfl
  simp [Pent.select,change,show j≠ -2 by omega,show j≠7 by omega,show j≠9 by omega,
    show j≠18 by omega,show j≠19 by omega,show j≠27 by omega,show j≠31 by omega]

theorem blank (p : Program) (q : State) (j : Int) (l : 44≤j) : input p q j=false := by
  rw [input,if_neg (by omega),Pent.blank _ _ l]

theorem Ready.prepared (l : Ready p i x q) : Down x ((p i).make (tape p (i+1))) :=
  LeftEq.trans l.1 (supply p i)
theorem Ready.written (l : Ready p i x q) :
    Job.Packet (run x 884) (tape p (i+1)) ((p i).next q) :=
  (p i).sent l.prepared l.2
theorem Ready.advance (l : Ready p i x q) :
    Ready p (i+1) (run x 7807) ((p i).next q) := by
  have v := l.written.returned
  rwa [←run_add] at v

theorem Path.later (e : Path p s) (a : Ready p i x (s i)) (n : Nat) :
    Ready p (i+n) (run x (7807*n)) (s (i+n)) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,run_add,←Nat.add_assoc,←e]
    exact ih.advance

theorem Path.reached (e : Path p s) (i : Nat) :
    Ready p i (run (input p (s 0)) (7807*i)) (s i) := by
  have l := e.later (start p (s 0)) i
  rwa [Nat.zero_add] at l

theorem Path.written (e : Path p s) (i : Nat) :
    Job.Packet (run (input p (s 0)) (7807*i+884)) (tape p (i+1)) (s (i+1)) := by
  rw [run_add,←e]
  exact (e.reached i).written

theorem Path.report (e : Path p s) (i : Nat) :
    Flash.Seen 27 (run (input p (s 0)) (7807*i+1339)) (s (i+1)) := by
  have f := (e.written i).flash
  rwa [←run_add,Nat.add_assoc] at f

theorem Path.detect (e : Path p s) (q : State) (t : Nat) :
    (Flash.alarm 27 q).fires (run (input p (s 0)) t) ↔
      ∃ i,t=7807*i+1339 ∧ s (i+1)=q := by
  constructor
  · intro a
    obtain ⟨i,l,m⟩ := Flash.nearby (k:=27) (by decide) t
    exact ⟨i,((e.report i).window (u:=t) (r:=q) l m).mp a⟩
  rintro ⟨i,rfl,g⟩
  exact (e.report i).read.mpr g

theorem route (p : Program) (q : State) : Path p (state p q) := fun _ => rfl

theorem Repeats.same (h : Repeats p n r) : tape p (n+r)=tape p n := by
  have eq (j : Nat) (hj : n≤j) (k : Nat) : build p (j+r) k=build p j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [build,build,h.2 _ hj,show j+r+1=j+1+r by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq n (Nat.le_refl _) _) j

theorem Repeats.determined (h : Repeats p n r) (q : State) :
    Determined (input p q) (-1-↑(2+7807*(n+r):Nat)) (2*(7807*(n+r))) := by
  have b := h.1
  apply determines (s:=7807*n) (d:=7807*r) (by omega) (by omega)
  intro j lo
  let i := j+7807*(n+r)+2
  have l : i<0 := by unfold i;omega
  have a := ((route p q).reached (n+r)).1 i l
  have c := ((route p q).reached n).1 i l
  rw [h.same,shift] at a
  rw [shift] at c
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,
    show j+↑(7807*(n+r):Nat)=i+ -2 by unfold i;omega,
    show j+↑(7807*r:Nat)+↑(7807*n:Nat)=i+ -2 by unfold i;omega]
  exact a.trans c.symm

theorem Repeats.built (h : Repeats p n r) (initial : List Bool → State) (w : List Bool) :
    (compile p n r initial).row w=input p (initial w) := by
  have a := h.determined 0
  funext j
  rw [Encoding.row]
  simp only [compile,Diagonal.Packets.Spatial.encode,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn]
  split
  · rename_i l
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    let b := Diagonal.Packets.Spatial.cut (input p 0) (2+7807*(n+r)) (2*(7807*(n+r)))
    have bound : 2≤b := by unfold b Diagonal.Packets.Spatial.cut;omega
    change j< -↑b at l
    rw [a.reduce,show (-1:Int)-↑(b+(-↑b-j-1).toNat)=j by omega]
    exact common _ _ _ _ (by omega)
  split
  · congr 1;omega
  rw [blank _ _ _ (by omega)]
  simp [Period.read]

theorem budget (p : Program) (n r : Nat) (initial : List Bool → State) (w : List Bool) :
    let a := compile p n r initial
    let t := 7807*(n+r)
    (a.data w).length+a.left.bits.length≤2+t+44+2^(2*t) :=
  Diagonal.Packets.Spatial.budget _ _ _ _ _ _

end Card
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
