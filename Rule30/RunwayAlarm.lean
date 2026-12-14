import Rule30.Runway
namespace Rule30.Runway
open Packet
open TritLatch (pulse origin stateBit)

def position (m d k : Nat) : Int := 1-216*(m:Int)-d+326*(k:Int)
def winding (d : Nat) : Fin 12 := ⟨(12-d%12)%12,by omega⟩

def Strip (x : Row) (m d : Nat) := ∀ k : Nat, k+d<m →
  Has x (position m d k) 326 (phase (winding d).val)

variable {x : Row} {m d k t h : Nat} {b a : Bool}

theorem Strip.pair (s : Strip x m d) (hi : k+d+1<m) :
    Has x (position m d k) 652 (adjacent (winding d).val) := by
  exact (s k (by omega)).append (m:=326) (b:=phase (winding d).val) (by
    rw [show position m d k+↑(326:Nat)=position m d (k+1) by unfold position;omega]
    exact s _ (by omega))

theorem Strip.prev (s : Strip (step x) m d) : Strip x m (d+1) := by
  intro i hi
  apply previous (winding (d+1))
  rw [show position m (d+1) i+1=position m d i by unfold position;omega]
  have e : phase ((winding (d+1)).val+1)=phase (winding d).val := by
    unfold phase winding
    congr 1
    dsimp only
    omega
  rw [adjacent,e]
  exact s.pair (by omega)

theorem Strip.past (s : Strip (run x d) m 0) : Strip x m d := by
  induction d generalizing x with
  | zero => exact s
  | succ d ih =>
    rw [Nat.add_comm,run_add] at s
    exact (ih s).prev

theorem Strip.silent (s : Strip x m d) (space : 4*d+4≤m) : ¬pulse.fires x := by
  let n := 216*m+d-7
  let i := n/326
  have v := s.pair (k:=i) (by unfold i n;omega)
  exact forbidden _ v (show n%326<326 by omega)
    (by unfold position i n;omega)

theorem Strip.guard (s : Strip (run x h) m 0) (space : 4*h+4≤m) (ht : t<h) :
    ¬pulse.fires (run x t) := by
  rw [←Nat.add_sub_of_le (Nat.le_of_lt ht),run_add] at s
  exact s.past.silent (by omega)

def belt (m : Nat) (i : Nat) :=
  if i<326*m then (trit.command 0).testBit (325-i%326)
  else TritLatch.back 0 (216*m) (i-326*m)

structure Linked (x : Row) (m : Nat) (b : Bool) : Prop where
  left : ∀ i : Nat, x (origin m-1-↑i)=belt m i
  reg : Has x (origin m) 16 (trit.state (stateBit b))

theorem Linked.packet (l : Linked x m b) (hi : k<m) :
    Has x (position m 0 k) 326 (trit.command 0) := by
  intro i h
  let r := 326*m-326*k-1-i
  have u := l.left r
  rw [belt,if_pos (by unfold r;omega),show 325-r%326=i by unfold r;omega,
    show origin m-1-↑r=position m 0 k+↑i by unfold origin position r;omega] at u
  exact u.symm

theorem Linked.strip (l : Linked x m b) : Strip x m 0 := by
  intro i hi
  exact (l.packet (k:=i) (by omega)).replace (by decide) (by decide +kernel)

theorem Linked.control (l : Linked x m b) :
    TritLatch.Controller x (216*m) 0 := by
  intro i
  have u := l.left (i+326*m)
  rw [belt,if_neg (by omega),Nat.add_sub_cancel,
    show origin m-1-↑(i+326*m:Nat)= -↑(216*m:Nat)-↑i by unfold origin;omega] at u
  exact u

private def extend (x : Row) (m : Nat) : Row := fun i =>
  if i<origin m then (trit.command 0).testBit (325-(origin m-1-i).toNat%326)
  else x i

private theorem Linked.full (l : Linked x m b) :
    trit.Ready (extend x m) (origin m) (stateBit b) (fun _ => 0) := by
  constructor
  · intro i hi
    rw [extend,if_neg (by omega)]
    exact l.reg i hi
  intro k i hi
  change i<326 at hi
  change (trit.command 0).testBit i =
    extend x m (origin m-326*((k:Int)+1)+i)
  rw [extend,if_pos (by omega),
    show 325-(origin m-1-(origin m-326*((k:Int)+1)+i)).toNat%326=i by omega]

private theorem Linked.same (l : Linked x m b) :
    TritLatch.Same x (extend x m) (216*m) := by
  intro i hi
  rw [extend]
  split
  · rename_i h
    let j := (origin m-1-i).toNat
    have u := l.left j
    rw [belt,if_pos (by unfold j origin;unfold origin at h;omega),
      show origin m-1-↑j=i by unfold j;omega] at u
    exact u
  rfl

def distance (h : Nat) (a : Bool) := 4*h+4+(if a then 0 else 1)

private theorem parity (h : Nat) (b a : Bool) :
    trit.advance (stateBit b) (fun _ => 0) (distance h a) = stateBit (b==a) := by
  have step (s : Fin 3) (n : Nat) :
      trit.advance s (fun _ => 0) (n+4)=trit.advance s (fun _ => 0) n := by
    simp only [Machine.advance]
    generalize trit.advance s (fun _ => 0) n = q
    match q with
    | 0 | 1 | 2 => rfl
  induction h with
  | zero => cases b <;> cases a <;> rfl
  | succ h ih =>
    rw [show distance (h+1) a=distance h a+4 by unfold distance;omega,step,ih]

def time (h : Nat) (a : Bool) := h+216*distance h a+21

/-- Only a condition on the row at the final handoff time is required.
Every earlier tick is covered, even if the source computation and the
right exterior are otherwise unknown. -/
theorem handoff (l : Linked (run x h) (distance h a) b) (t : Nat) :
    pulse.fires (run x t) ↔ time h a≤t ∧ (t-time h a)%17=0 ∧ b=a := by
  by_cases lt : t<h
  · have quiet := l.strip.guard (by unfold distance;omega) lt
    simp [quiet,show ¬time h a≤t by unfold time;omega]
  have v := TritLatch.delivers l.control l.same l.full (parity h b a) (t-h)
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt),Nat.sub_sub,
    show 216*distance h a+21≤t-h ↔ time h a≤t by unfold time;omega,
    show h+(216*distance h a+21)=time h a by unfold time;omega,beq_iff_eq] at v
  exact v

end Rule30.Runway
