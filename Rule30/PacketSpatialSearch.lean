import Rule30.PacketSpatial

/-!
Compute a western cycle by finding the first repeated window of the
spatial recurrence. Only finitely many bits of the supplied row are
queried. The search stops as soon as it finds a collision.
-/
namespace Rule30.Diagonal.Packets.Spatial
open Plan.Packed (pack pack_lt pack_bit)

structure Cycle where
  start : Nat
  last : Nat
deriving DecidableEq, Repr

def Cycle.period (c : Cycle) := c.last+1
def Cycle.stop (c : Cycle) := c.start+c.period

private def find (f : Nat → Nat) (j : Nat) : Nat → Cycle
  | 0 => ⟨0,0⟩
  | n+1 =>
    match (List.range (j+1)).find? (fun i => f i == f (j+1)) with
    | none => find f (j+1) n
    | some i => ⟨i,j-i⟩

private theorem found (f : Nat → Nat) (j n i k : Nat)
    (h : j<k) (l : i<k) (e : f i=f k) (z : k≤j+n) :
    let c := find f j n
    c.stop≤k ∧ f c.start=f c.stop := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [find]
    cases a : (List.range (j+1)).find? (fun i => f i == f (j+1)) with
    | none =>
      have m : j+1<k := by
        by_cases v : j+1=k
        · subst k
          have g := List.find?_eq_none.mp a _ (List.mem_range.mpr l)
          simp [e] at g
        omega
      exact ih _ m (by omega)
    | some b =>
      have g := List.mem_range.mp (List.mem_of_find?_eq_some a)
      have p : f b=f (j+1) := eq_of_beq (List.find?_some (p:=fun i => f i == f (j+1)) a)
      simp only [Cycle.stop,Cycle.period,show b+(j-b+1)=j+1 by omega]
      exact ⟨h,p⟩

def window (r : Row) (a : Int) (w k : Nat) :=
  pack (fun i => r (a-k+(i+1))) w

def scan (r : Row) (a : Int) (w : Nat) := find (window r a w) 0 (2^w)

theorem scan_bound (r : Row) (a : Int) (w : Nat) :
    let c := scan r a w
    c.stop≤2^w ∧ window r a w c.start=window r a w c.stop := by
  obtain ⟨i,j,l,h,e⟩ := Cascade.duplicate (2^w) (window r a w) (fun _ => pack_lt _ _)
  obtain ⟨p,g⟩ := found (window r a w) 0 (2^w) i j (by omega) l e (by omega)
  exact ⟨Nat.le_trans p h,g⟩

variable {r : Row} {a : Int} {w : Nat}

theorem Determined.cycle (h : Determined r a w) (k : Nat) :
    let c := scan r a w
    r (a-c.stop-k)=r (a-c.start-k) := by
  let c := scan r a w
  have step (n : Nat) :
      ∀ i : Nat, 0<i → i≤w → r (a-c.stop-n+i)=r (a-c.start-n+i) := by
    induction n with
    | zero =>
      intro i pos hi
      have p := congrArg (fun v => v.testBit (i-1)) (scan_bound r a w).2.symm
      dsimp only [window] at p
      rw [pack_bit,pack_bit] at p
      simp only [decide_eq_true (show i-1<w by omega),Bool.true_and] at p
      rw [show (↑(i-1:Nat):Int)+1=↑i by omega] at p
      simpa using p
    | succ n ih =>
      intro i pos hi
      by_cases v : i=1
      · rw [v,show a-c.stop-↑(n+1:Nat)+↑(1:Nat)=a-c.stop-n by omega,
          show a-c.start-↑(n+1:Nat)+↑(1:Nat)=a-c.start-n by omega]
        exact h _ (by omega) _ (by omega) ih
      rw [show a-c.stop-↑(n+1:Nat)+i=a-c.stop-n+↑(i-1:Nat) by omega,
        show a-c.start-↑(n+1:Nat)+i=a-c.start-n+↑(i-1:Nat) by omega]
      exact ih _ (by omega) (by omega)
  exact h _ (by omega) _ (by omega) (step k)

end Rule30.Diagonal.Packets.Spatial
