import Rule30.GridWireSignal

/-!
A packet follows a clear interval. To prove transport we compare to
an auxiliary row with the alternating pattern continued to infinity.
The two evolutions agree through the crossing, even on the packet's
western side. The auxiliary row never enters the actual computation.
-/
namespace Rule30.Grid.Wire
open DelayWord
open Ruler (frame)

def roof (x : Row) (r : Int) : Row := fun i => if i≤r then x i else pad i

theorem upper (x : Row) (r : Int) (t : Nat) (i : Int) (h : r<i) :
    frame (roof x r) t i=pad (i+↑t) := by
  rw [Ruler.frame]
  exact still (x:=roof x r) (r:=r) (b:=i+↑t+(i+↑t)%2)
    (fun k l _ => by rw [roof,if_neg (by omega)]) (by omega) _ _ (by omega) (by omega)

theorem lead (x : Row) (r : Int) (t : Nat) :
    frame (roof x r) (t+1) r= !frame (roof x r) t r := by
  rw [HiddenTile.advance,upper x r t (r+1) (by omega),upper x r t (r+2) (by omega),localRule]
  have c : (pad (r+1+↑t) || pad (r+2+↑t))=true := by
    simp only [pad,Bool.or_eq_true,decide_eq_true_eq]
    omega
  rw [c,Bool.xor_true]

theorem leading_pair (x : Row) (r : Int) (i : Int) (l : r≤i) :
    frame (roof x r) 2 i=roof x r i := by
  by_cases e : i=r
  · rw [e,lead _ _ 1,lead _ _ 0,Bool.not_not,Ruler.origin]
  rw [upper _ _ _ _ (by omega),roof,if_neg (by omega),pad,pad,
    show (i+↑(2:Nat))%2=i%2 by omega]

/-- The triangular update makes each extra cell cost at most one
period doubling. This bound works for every possible payload. -/
theorem doubled (x : Row) (r : Int) (k : Nat) :
    ∀ i≥r-↑k,frame (roof x r) (2*2^k) i=roof x r i := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,Int.natCast_zero,Int.sub_zero]
    exact leading_pair x r
  | succ k ih =>
    intro i l
    have f := Ladder.toggle (z:=frame (roof x r) (2*2^k)) (u:=roof x r) (j:=i)
      (fun j b => ih _ (by omega)) (2*2^k)
    rw [Bool.xor_self,Bool.false_xor] at f
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,Ruler.add,f]

theorem multiple (x : Row) (r : Int) (k m : Nat) :
    ∀ i≥r-↑k,frame (roof x r) (2*2^k*m) i=roof x r i := by
  induction m with
  | zero => intro i _;rw [Nat.mul_zero,Ruler.origin]
  | succ m ih =>
    intro i l
    rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ l,doubled x r k _ l]

theorem reflection {w : Digits} {j n : Nat} (h : clear w j n)
    (t : Nat) (u : t≤2*n) (i : Int) (l : i≤site j+1) :
    run (row w) t i=run (roof (row w) (site (j+n))) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,roof]
    split
    · rfl
    next d => exact interval h i (by omega) l
  | succ t ih =>
    by_cases e : i=site j+1
    · rw [e,ahead h _ _ (by have := positions j n;omega) (by omega)]
      symm
      exact still (x:=roof (row w) (site (j+n))) (r:=site (j+n)) (b:=site j+1)
        (fun i g _ => by rw [roof,if_neg (by omega)]) (by unfold site;omega)
        _ _ (by have := positions j n;omega) (by omega)
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ l,
      ih (by omega) _ (by omega)]

/-- After traversing n clear stations, the marker and m literal
digits have their original values, as do all intervening spacers. -/
theorem transport {w : Digits} {j n : Nat} (h : clear w j n) (m : Nat) (g : 4^m∣n)
    (i : Int) (l : site (j+m)≤i) (u : i≤site j) :
    run (row w) (2*n) i=row w (i-↑(2*n)) := by
  let r := site (j+n)
  have d : 2^(2*m)∣n := by rw [Nat.pow_mul];exact g
  obtain ⟨a,f⟩ := d
  have lo : r-↑(2*m)≤i-↑(2*n) := by unfold r site at *;omega
  have hi : i-↑(2*n)≤r := by unfold r site at *;omega
  have b := multiple (row w) r (2*m) a (i-↑(2*n)) lo
  rw [Nat.mul_assoc,←f,Ruler.frame,Int.sub_add_cancel,
    show roof (row w) r (i-↑(2*n))=row w (i-↑(2*n)) by rw [roof,if_pos hi]] at b
  exact (reflection h (2*n) (by omega) i (by omega)).trans b

theorem lands {w : Digits} {j n : Nat} (h : clear w j n) {m : Nat} (g : 4^m∣n)
    (k : Nat) (l : k≤m) :
    run (row w) (2*n) (site (j+k))=w (j+n+k) ∧
      run (row w) (2*n) (site (j+k)+1)=true := by
  have p : site (j+k)-↑(2*n)=site (j+n+k) := by unfold site;omega
  constructor
  · rw [transport h m g _ (by unfold site;omega) (by unfold site;omega),p,literal]
  by_cases f : k=0
  · rw [f,Nat.add_zero]
    exact boundary h _ (by omega)
  rw [transport h m g _ (by unfold site;omega) (by unfold site;omega),
    show site (j+k)+1-↑(2*n)=site (j+n+k)+1 by omega,spacer]

end Rule30.Grid.Wire
