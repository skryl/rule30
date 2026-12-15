import Rule30.TwoSixValveJointTape

/-!
A one-hot pointer and both unit bits at physical dates
0, 10, 11 and 12 in every complete lap. The phase names
index the same four source states as the earlier layout.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Ruler (frame)
open Packet (evolve)

def pc (p : Nat) (q : Ray.Label 5) : Nat :=
  match p with
  | 0 => if q=0 then 4 else 31
  | 6 => if q=1 then 8 else if q=2 then 2 else 21
  | 7 => if q=0 then 8 else if q=3 then 2 else if q=4 then 1 else 20
  | _ => if q=2 then 5 else if q=5 then 8 else 19

def lowX (p : Nat) := if p=6 then 16 else if p=7 then 5 else 15
def lowY (p : Nat) := if p=0 then 17 else if p=6 then 3 else if p=7 then 7 else 11

def Shows (u : Row) (p : Nat) (c : Ray.State 5) :=
  (∀ q, u (-4+pc p q)=decide (q=c.pc)) ∧
  ∃ a b w, Tape u a b w ∧
    c.x=a+(u (-4+lowX p)).toNat ∧ c.y=b+(u (-4+lowY p)).toNat

private theorem display (p : Nat) (k : Checkpoint p) (x y : Bool)
    (g : p=8 → x=true → y=true) :
    let v := evolve (head x y) (tick p)
    (∀ q, pc p q<32 ∧ v.testBit (pc p q)=decide (q=Rotor.control p x y)) ∧
      lowX p<32 ∧ lowY p<32 ∧ v.testBit (lowX p)=X p x ∧ v.testBit (lowY p)=Y p x y := by
  rcases k with rfl|rfl|rfl|rfl <;> decide +revert +kernel

variable {u : Row} {x y p w : Nat} {c d : Ray.State 5}

theorem Shows.unique (h : Shows u p c) (g : Shows u p d) : c=d := by
  obtain ⟨r,a,b,n,l,e,f⟩ := h
  obtain ⟨k,a',b',n',v,q,z⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := l.unique v
  have t := (r c.pc).symm.trans (k c.pc)
  rw [decide_eq_true rfl,eq_comm,decide_eq_true_eq] at t
  cases c;cases d
  simp_all

theorem Ready.shows (h : Ready u x y w) (k : Checkpoint p) (g : p=8 → Live x y) :
    Shows (frame u (tick p)) p (shown p x y) := by
  obtain ⟨f,l,r,q,z⟩ := display p k (positive x) (positive y)
    (fun e t => decide_eq_true (g e (of_decide_eq_true t)))
  have m : tick p≤12 := by unfold tick;unfold Checkpoint at k;split <;> omega
  have e (i : Nat) (a : i<32) :
      frame u (tick p) (-4+i)=(evolve (head (positive x) (positive y)) (tick p)).testBit i := by
    rw [frame,h.top.after (m:=32) _ (by omega) _ a]
    congr 1;omega
  exact ⟨fun j => (e _ (f j).1).trans (f j).2,_,_,_,h.visible k,
    by rw [e _ l,q];rfl, by rw [e _ r,z];rfl⟩

end Rule30.Two.Six.Valve.Rotor.Joint
