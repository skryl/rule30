import Rule30.Quad.FunnelRoute

/-!
A fixed left background for all inputs. Every visit selects one of
two sites, computes a record and returns it to the next selector.
The ordinary orbit and the local tests are separate statements.
-/
namespace Rule30.Quad.Funnel
open Compact (Suffix)
open Shuttle (mark delay)

def seed (n d a : Nat) : Row := fun i =>
  if i≤0 then wire n d (-i).toNat else a.testBit (i-1).toNat

theorem prepared (n d a : Nat) : Ready (seed n d a) 0 n d := by
  intro i
  rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]

theorem initial (n d a : Nat) : Suffix (seed n d a) 1 a := by
  intro i
  rw [seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]

theorem blank (n d a : Nat) (i : Int) (hi : 2+↑a.log2≤i) :
    seed n d a i=false := by
  rw [seed,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))

theorem tail (n d : Nat) :
    ∃ u k : Nat, 0<k ∧ u+k≤(device n d).state.count ∧ ∀ a : Nat,
      (∀ i≤-(u:Int), seed n d a (i-k)=seed n d a i) ∧
      ∀ i : Int, i≥2+↑a.log2 → seed n d a i=false := by
  obtain ⟨u,k,pos,bnd,h⟩ := (device n d).periodic
  refine ⟨u,k,pos,bnd,fun a => ⟨?_,blank _ _ _⟩⟩
  intro i hi
  rw [seed,seed,if_pos (by omega),if_pos (by omega),
    show (-(i-↑k)).toNat=(-i).toNat+k by omega]
  exact h _ (by omega)

def epoch (x : Row) (n d k : Nat) := run x (k*period n d)
def origin (j : Int) (d k : Nat) := j+↑(k*d)

variable {x : Row} {j : Int} {n d : Nat}

theorem Ready.all (h : Ready x j n d) (k : Nat) :
    Ready (epoch x n d k) (origin j d k) n d := by
  induction k with
  | zero => simpa [epoch,origin,run] using h
  | succ k ih =>
    rw [epoch,Nat.succ_mul,run_add,origin,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact ih.next.1

def visit (x : Row) (n d k : Nat) := run x (k*period n d+access n d)
def site (j : Int) (n d k : Nat) := slot (origin j d k) n d
def old (x : Row) (j : Int) (n d k : Nat) := epoch x n d k (origin j d k+1)
def result (x : Row) (j : Int) (n d k : Nat) :=
  let y := visit x n d k
  let i := site j n d k
  if old x j n d k then !y (i+3) else y (i+2)

theorem Ready.continues (h : Ready x j n d) (k : Nat) :
    let y := visit x n d k
    let i := site j n d k
    let b := result x j n d k
    Live y (origin j d k) n d ∧
    y (i+1)=old x j n d k ∧ (third y i ↔ old x j n d k=true) ∧
    run x (k*period n d+record n d) i=b ∧
    old x j n d (k+1)=b ∧
    (third (visit x n d (k+1)) (site j n d (k+1)) ↔ b=true) := by
  have w := h.all k
  have e : result x j n d k=Funnel.answer (epoch x n d k) (origin j d k) n d := by
    rw [w.answer,result,visit,run_add]
    rfl
  have u : old x j n d (k+1)=result x j n d k := by
    rw [e,old,epoch,Nat.succ_mul,run_add,origin,Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact w.next.2
  dsimp only
  refine ⟨?_,?_,?_,?_,u,?_⟩
  · rw [visit,run_add];exact w.live
  · rw [visit,run_add];exact w.access.2.1
  · rw [visit,run_add];exact w.routing
  · rw [e,run_add];exact w.write.2
  rw [visit,run_add,←u]
  exact (h.all (k+1)).routing

/-- The same sites at every round, including the returned record. -/
theorem stationary (a k : Nat) :
    let x := seed 1 0 a
    let y := run x (k*368+341)
    let b := if run x (k*368) 1 then !y 18 else y 17
    Live y 0 1 0 ∧ y 16=run x (k*368) 1 ∧
    (third y 15 ↔ run x (k*368) 1=true) ∧
    run x (k*368+346) 15=b ∧ run x ((k+1)*368) 1=b ∧
    (third (run x ((k+1)*368+341)) 15 ↔ b=true) := by
  have h := (prepared 1 0 a).continues k
  dsimp only [old,result,site] at h
  rw [show origin 0 0 k=0 by simp [origin],show origin 0 0 (k+1)=0 by simp [origin]] at h
  exact h

theorem moving (a k : Nat) :
    let x := seed 1 1 a
    Live (run x (k*378+351)) k 1 1 ∧
    run x (k*378+356) (↑k+16)=run x ((k+1)*378) (↑k+2) := by
  have h := (prepared 1 1 a).continues k
  have z := h.1
  have u := h.2.2.2.1.trans h.2.2.2.2.1.symm
  rw [show origin 0 1 k=↑k by simp [origin]] at z
  rw [old,show site 0 1 1 k=↑k+16 by unfold site slot origin mark;omega,
    show origin 0 1 (k+1)+1=↑k+2 by unfold origin;omega] at u
  exact ⟨z,u⟩

theorem expanding (a : Nat) (bound : Int) :
    let x := seed 1 1 a
    ∃ k : Nat, bound<↑k ∧ (∀ i≥(k:Int), x i=false) ∧
      Live (run x (k*378+351)) k 1 1 ∧
      run x (k*378+356) (↑k+16)=run x ((k+1)*378) (↑k+2) := by
  let k := bound.toNat+a.log2+2
  exact ⟨k,by unfold k;omega,fun i hi => blank _ _ _ _ (by unfold k at hi;omega),moving a k⟩

end Rule30.Quad.Funnel
