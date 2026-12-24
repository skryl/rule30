import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderWrite
import Rule30.Cascade

/-! The repeated terminal operation fixes a western lead but cannot
repeat the whole row. A finite window bound will suffice. The key
is to reconstruct a cell from the cells east of it over a putative
spacetime period. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
open Carrier (ray Agree)
open Plan.Packed (pack pack_bit pack_lt)

def view (x : Row) (n : Nat) := shift (ray x (5*n)) (2*↑n)

theorem zero (x : Row) : view x 0=x := by funext j;simp [view,shift,ray,Rule30.run]

theorem plus (x : Row) (m n : Nat) : view (view x m) n=view x (m+n) := by
  funext j
  rw [view,view,view,translate,← Carrier.add,Nat.mul_add,shift,shift,shift]
  congr 1
  omega

theorem duplicate (x : Nat → Row) (w : Nat) :
    ∃i j : Nat,i<j ∧ j≤2^w ∧ ∀k : Int,0<k → k≤↑w → x i k=x j k := by
  let f := fun i k : Nat => x i (↑k+1)
  obtain ⟨i,j,L,B,E⟩ := Cascade.duplicate (2^w) (fun i => pack (f i) w)
    (fun _ => pack_lt _ _)
  refine ⟨i,j,L,B,?_⟩
  intro k a b
  let t := (k-1).toNat
  have r := congrArg (fun n : Nat => n.testBit t) E
  dsimp only at r
  rw [pack_bit,pack_bit,decide_eq_true (show t<w by unfold t;omega),Bool.true_and,
    Bool.true_and] at r
  unfold f at r
  rw [show (↑t:Int)+1=k by unfold t;omega] at r
  exact r

/-- The right edge of a cone is permutive in its western endpoint. -/
private theorem recover (x : Row) (n : Nat) (i j : Int)
    (later : ray x n (i+2*↑n)=ray x n (j+2*↑n))
    (known : ∀k : Int,0<k → k≤2*↑n → x (i+k)=x (j+k)) : x i=x j := by
  induction n generalizing x i j with
  | zero => simpa [ray,Rule30.run] using later
  | succ n ih =>
    rw [Nat.add_comm,Carrier.add,show i+2*↑(1+n:Nat)=i+2+2*↑n by omega,
      show j+2*↑(1+n:Nat)=j+2+2*↑n by omega] at later
    have r := ih (ray x 1) (i+2) (j+2) later (by
      intro k a b
      rw [Carrier.advance,Carrier.advance,show ray x 0=x by funext k;simp [ray,Rule30.run]]
      rw [show i+2+k-2=i+k by omega,show j+2+k-2=j+k by omega,
        show i+2+k-1=i+(k+1) by omega,show j+2+k-1=j+(k+1) by omega,
        show i+2+k=i+(k+2) by omega,show j+2+k=j+(k+2) by omega,
        known k a (by omega),known (k+1) (by omega) (by omega),known (k+2) (by omega) (by omega)])
    rw [Carrier.advance,Carrier.advance,show ray x 0=x by funext k;simp [ray,Rule30.run],
      Int.add_sub_cancel,Int.add_sub_cancel,show i+2-1=i+1 by omega,
      show j+2-1=j+1 by omega,known 1 (by decide) (by omega),
      known 2 (by decide) (by omega)] at r
    simpa [localRule] using r

def cap (p : Nat) := 14*2^(10*p)+8*p

private theorem pull {x : Row} {p : Nat} (h : Agree (↑(cap p)) x (view x p))
    (pos : 0<p) {i j : Int} (li : i≤14*↑(2^(10*p):Nat)) (lj : j≤14*↑(2^(10*p):Nat))
    (g : ∀k : Int,0<k → k≤10*↑p → x (i+k)=x (j+k)) : x i=x j := by
  apply recover x (5*p) i j
  · have z := g (8*↑p) (by omega) (by omega)
    rw [h _ (by unfold cap;omega),h (j+8*↑p) (by unfold cap;omega)] at z
    rw [view,shift,shift,show 2*↑p+(i+8*↑p)=i+2*↑(5*p:Nat) by omega,
      show 2*↑p+(j+8*↑p)=j+2*↑(5*p:Nat) by omega] at z
    exact z
  exact fun k a b => g k a (by omega)

theorem retreat {x : Row} {p : Nat} (h : Agree (↑(cap p)) x (view x p))
    (pos : 0<p) {i j : Int} (li : i≤14*↑(2^(10*p):Nat)) (lj : j≤14*↑(2^(10*p):Nat))
    (g : ∀k : Int,0<k → k≤10*↑p → x (i+k)=x (j+k)) (d : Nat) :
    x (i-↑d)=x (j-↑d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    apply pull h pos (by omega) (by omega)
    intro k a b
    by_cases r : k>↑d
    · rw [show i-↑d+k=i+(k-↑d) by omega,show j-↑d+k=j+(k-↑d) by omega]
      exact g _ (by omega) (by omega)
    rw [show i-↑d+k=i-↑(↑d-k:Int).toNat by omega,show j-↑d+k=j-↑(↑d-k:Int).toNat by omega]
    exact ih _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Wake
