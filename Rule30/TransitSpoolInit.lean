import Rule30.TransitSpoolSignal

/-!
Finite program word, literal inputs and free memory on blank tails.
The marker for the first operation comes up already on the seed.
-/
namespace Rule30.Transit.Spool.Table
open Ruler (frame)

variable {k n i t w : Nat} {x : Row} (s : Table k n)

def seed (w : Nat) (a b : Bool) (mem : Nat → Bool) : Row := fun j =>
  if 0≤j then s.program w 0 j else if j= -1 then a else if j= -2 then b
    else if -2-↑k≤j then mem (-3-j).toNat else false

theorem installed (w : Nat) (a b : Bool) (mem : Nat → Bool) :
    s.Ready w 0 (s.seed w a b mem) :=
  fun _ l => if_pos l

theorem literal (w : Nat) (a b : Bool) (mem : Nat → Bool) :
    let x := s.seed w a b mem
    x (-1)=a ∧ x (-2)=b ∧ ∀ i : Nat, i<k → x (-3-↑i)=mem i := by
  refine ⟨rfl,rfl,?_⟩
  intro i l
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show ((-3:Int)-(-3-↑i)).toNat=i by omega]

theorem exterior (w : Nat) (a b : Bool) (mem : Nat → Bool)
    (j : Int) (h : j< -2-↑k ∨ ↑s.width≤j) : s.seed w a b mem j=false := by
  rcases h with l|l
  · rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [seed,if_pos (by omega)]
  exact ((s.blank _).keep _) j l

theorem time_step (l : i<n) : s.tick i+s.wait i=s.tick (i+1) ∧ 0<s.wait i := by
  have a := s.sum (i:=i+1) l
  have b := s.sum (Nat.le_of_lt l)
  have c := s.wait_add l
  have d := s.increase (i:=i) (j:=i+1) (by omega) l
  omega

theorem transfer (h : s.Ready w 0 x) (l : i<n) (u : w<2^n) :
    Effect k (frame x (s.tick i)) (frame x (s.tick (i+1))) (w.testBit i) := by
  rw [←(s.time_step l).1,Ruler.add]
  exact s.operation (s.reached (Nat.le_of_lt l) h) u l

theorem chain (h : s.Ready w 0 x) (l : i≤n) (u : w<2^n) :
    Effect k x (frame x (s.tick i)) (total w i) := by
  induction i with
  | zero =>
    rw [s.zero,Ruler.origin,total]
    exact ⟨rfl,by simp,fun _ _ => rfl⟩
  | succ i ih =>
    have old := ih (by omega)
    have e := s.transfer h l u
    refine ⟨e.1.trans old.1,?_,fun j v => (e.2.2 j v).trans (old.2.2 j v)⟩
    rw [e.2.1,old.1,old.2.1,total]
    cases x (-1) <;> simp [Bool.xor_assoc]

theorem output (l : i≤n) (u : w<2^n) (a b : Bool) (mem : Nat → Bool) :
    let y := frame (s.seed w a b mem) (s.tick i)
    y (-1)=a ∧ y (-2)=(b ^^ (a && total w i)) ∧
      ∀ j : Nat, j<k → y (-3-↑j)=mem j := by
  have q := s.chain (s.installed w a b mem) l u
  have r := s.literal w a b mem
  exact ⟨q.1,q.2.1,fun j v => (q.2.2 j v).trans (r.2.2 j v)⟩

end Rule30.Transit.Spool.Table
