import Rule30.ForwardChainClock

/-!
Physical sweeps and a counterfactual about a single written flag.
The ordinary sweep theorems contain no edits. The later theorems
compare two rows equal off that one cell, evolved by Rule 30 alone.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

theorem Snapshot.congr {x y z w x' y' z' w' : Tape} {i : Nat} {m : Command} {s : Bool}
    (a : Snapshot x y z w i m s)
    (h : ∀ j≤i+71+3*m.gap,x' j=x j ∧ y' j=y j ∧ z' j=z j ∧ w' j=w j) :
    Snapshot x' y' z' w' i m s := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← a.cells,read,read,(h _ (by omega)).1,(h _ (by omega)).1,
      (h _ (by omega)).1,(h _ (by omega)).1]
  · exact (h _ (by omega)).2.1.trans a.yes
  · exact (h _ (by omega)).2.1.trans a.no
  · exact (h _ (by omega)).2.2.1.trans a.selector
  · exact (h _ (by omega)).2.2.1.trans a.selected
  · exact (h _ (by omega)).1.trans a.clear
  · rw [(h _ (by omega)).2.2.1,(h _ (by omega)).2.2.1,
      (h _ (by omega)).2.1,(h _ (by omega)).2.1,a.written]
  intro k t
  rw [(h _ (by omega)).2.2.2,(h _ (by omega)).2.2.1,a.relayed k t]

variable (p : Program) (s : Bool) {i n m k : Nat}

theorem fits (a : i≤n+1) (r : Nat) :
    base p i+71+3*(p i).gap<width p n r := by
  have e := ordered p (show i+1≤n+2 by omega)
  rw [base] at e
  unfold Command.width stride at e
  unfold width
  omega

theorem swept (a : i≤n+1) :
    Snapshot (frame p s n i) (frame p s n (i+1)) (frame p s n (i+4)) (frame p s n (i+5))
      (base p i) (p i) (value p s i) := by
  apply (inspect p s i).congr
  intro j h
  have t (r : Nat) := read_at p s n r j (Nat.lt_of_le_of_lt h (fits p a r))
  exact ⟨t _,t _,t _,t _⟩

theorem linked (a : i≤n) :
    frame p s n (i+5) (base p (i+1)+4)=frame p s n (i+4) (flag p i) := by
  rw [flag,(swept p s (show i≤n+1 by omega)).answer]
  exact (swept p s (show i+1≤n+1 by omega)).selector

theorem future (b : n≤m) (r k : Nat) : stamp p n r≤stamp p m (r+k) := by
  have a : stamp p n r≤stamp p m r := by
    unfold stamp date
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (wider p b r)) _
  exact Nat.le_trans a (chain_time p m (by omega))

theorem wait_later (y : Tape) (b : n≤m) (r k j : Nat) (h : j<width p n r) :
    atTime y (stamp p m (r+k)-stamp p n r) j=passes y k j := by
  have a := chain_time p n (show r≤r+k by omega)
  have c : stamp p n (r+k)≤stamp p m (r+k) := future p b (r+k) 0
  rw [show stamp p m (r+k)-stamp p n r=(stamp p n (r+k)-stamp p n r)+
    (stamp p m (r+k)-stamp p n (r+k)) by omega,← following,
    retained p _ b (r+k) _ (by unfold width at *;omega),elapsed p _ _ _ _ _ h]

theorem revisit (b : n≤m) (r j : Nat) (h : j<width p n r) :
    frame p s m r j=frame p s n r j := by
  rw [read_at _ _ _ _ _ (Nat.lt_of_lt_of_le h (wider p b r)),read_at _ _ _ _ _ h]

/-- Change only the flag at its actual write date. -/
def edited (p : Program) (s : Bool) (n i : Nat) (v : Bool) :=
  replace (frame p s n (i+4)) (flag p i) v

def later (p : Program) (s : Bool) (n i : Nat) (v : Bool) (m k : Nat) :=
  atTime (edited p s n i v) (stamp p m (i+4+k)-stamp p n (i+4))

theorem probe_run (b : n≤m) (v : Bool) (i k j : Nat) (h : j<width p n (i+4)) :
    later p s n i v m k j=passes (probe p s i v) k j := by
  rw [later,wait_later p _ b _ _ _ h]
  refine Loop.prefix_equal (n:=width p n (i+4)) ?_ _ _ h
  intro t u
  rw [edited,probe,replace,replace,read_at _ _ _ _ _ u]

theorem flag_wire (b : n≤m) (a : i≤n) (v : Bool) (q : k≤(p i).gap) :
    later p s n i v m 1 (flag p i+3*k)=v := by
  have z := fits p (show i≤n+1 by omega) (i+4)
  rw [probe_run p s b _ _ _ _ (by unfold flag;omega)]
  exact delivery _ _ _ _ _ q

theorem flag_control (b : n≤m) (a : i+k≤n) (v : Bool) :
    let j := i+1+k
    let y := later p s n i v m (k+1)
    let t := value (shift p (i+1)) v k
    y (base p j+4)=t ∧ y (flag p j)=(p j).data.eval t := by
  have h := fits p (show i+1+k≤n+1 by omega) (i+4)
  dsimp only
  rw [probe_run p s b _ _ _ _ (by omega),probe_run p s b _ _ _ _ (by unfold flag;omega)]
  exact response _ _ _ _ _

end Rule30.Twin.Dual.Chain
