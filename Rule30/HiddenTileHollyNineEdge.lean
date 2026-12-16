import Rule30.HiddenTileHollyNinePass

/-! Propagate a known finite prefix and a set of five-bit
endings. Every further cell to the east can be arbitrary. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Edge
open Ruler (frame)
open Plan.Packed (join update pack pack_lt pack_bit ones ones_bit)
open Rule30.Packet (Has agree evolve)

def ending (x : Row) (n : Nat) : Fin 32 :=
  ⟨Plan.Packed.pack (fun i => x (↑n+↑i)) 5,pack_lt _ _⟩
def piece (n a v : Nat) := Plan.Packed.update 1 (join 1 2 (a >>> (n-2)) v)

structure Prefix (x : Row) (n a m : Nat) : Prop where
  fixed : Has x 0 n a
  openEnd : m.testBit (ending x n).val=true

def spread (k v : Nat) :=
  (if k=0 then 1 else if k=1 then 65537 else if k=2 then 16843009 else
    if k=3 then 286331153 else if k=4 then 1431655765 else 4294967295) <<< (v &&& ones (5-k))

def covers (m k v : Nat) := (m &&& spread k v) == spread k v

private theorem cover {m k v : Nat} (l : k≤5) (g : covers m k v=true)
    (b : Fin 32) (a : agree (5-k) v b.val=true) : m.testBit b.val=true := by
  have table : ∀r : Fin 6,∀j : Fin 32,(spread r.val j.val).testBit j.val=true := by decide +kernel
  have e : (spread k v).testBit b.val=true := by
    rw [agree,beq_iff_eq] at a
    rw [spread,a]
    exact table ⟨k,by omega⟩ b
  have h := congrArg (fun z : Nat => z.testBit b.val) (beq_iff_eq.mp g)
  simpa [Nat.testBit_and,e] using h

def pass (n a m k u : Nat) :=
  decide (2≤n ∧ k≤5 ∧ ∀v : Fin 32,m.testBit v.val=true →
    agree k (piece n a v.val) (Plan.Packed.update 1 a >>> (n-2))=true ∧
    covers u k (piece n a v.val >>> k)=true)

variable {x : Row} {n a m u k v w : Nat}

theorem begin (h : Has x 0 n a) : Prefix x n a 4294967295 :=
  ⟨h,(by decide : ∀ i : Fin 32,(4294967295:Nat).testBit i.val=true) (ending x n)⟩

theorem ending.has (x : Row) (n : Nat) : Has x n 5 (ending x n).val := by
  intro i h
  dsimp only [ending]
  simp [pack_bit,h]

theorem Prefix.tip (h : Prefix x n a m) (l : 2≤n) :
    Has (frame x 1) (↑(n-2:Nat)) 5 (piece n a (ending x n).val) := by
  have z : Has x (↑(n-2:Nat)) 2 (a >>> (n-2)) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h.fixed _ (by omega)]
    congr 1;omega
  have b : Has x (↑(n-2:Nat)+↑(2:Nat)) 5 (ending x n).val := by
    rw [show (↑(n-2:Nat):Int)+↑(2:Nat)=↑n by omega]
    exact ending.has x n
  have e := (z.append b).after (m:=5) 1 (by decide)
  intro i hi
  rw [frame,show (↑(n-2:Nat):Int)+↑i+↑(1:Nat)=↑(n-2:Nat)+↑(1:Nat)+↑i by omega]
  exact e _ hi

private theorem bit (h : agree n a v=true) (l : k<n) : a.testBit k=v.testBit k := by
  have e := congrArg (fun b : Nat => b.testBit k) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,l] using e

theorem Prefix.step (h : Prefix x n a m) (g : pass n a m k u=true) :
    Prefix (frame x 1) (n-2+k) (Plan.Packed.update 1 a) u := by
  rw [pass,decide_eq_true_eq] at g
  obtain ⟨l,b,p⟩ := g
  obtain ⟨j,z⟩ := p _ h.openEnd
  have d := h.tip l
  constructor
  · intro i hi
    by_cases r : i<n-2
    · rw [frame,show (0:Int)+↑i+↑(1:Nat)=0+↑(1:Nat)+↑i by omega]
      exact h.fixed.after (m:=n-2) 1 (by omega) i r
    have e := bit (k:=i-(n-2)) j (by omega)
    rw [Nat.testBit_shiftRight,show n-2+(i-(n-2))=i by omega,d _ (by omega),
      show (↑(n-2:Nat):Int)+↑(i-(n-2))=0+↑i by omega] at e
    exact e.symm
  apply cover b z
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,ones_bit]
  by_cases r : i<5-k
  · rw [Nat.testBit_shiftRight,d _ (by omega),ending.has _ _ _ (by omega),
      show (↑(n-2:Nat):Int)+↑(k+i)=↑(n-2+k:Nat)+↑i by omega]
  simp [r]

/-- Thirty-five bits per step specify the number of additional
common cells and the next admissible set of five-bit endings. -/
def check (goal : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,a,_,_ => decide (24≤n) && agree 24 a goal
  | t+1,n,a,m,c =>
    let keep := c &&& 7
    let next := (c >>> 3) &&& 4294967295
    pass n a m keep next &&
      check goal t (n-2+keep) (Plan.Packed.update 1 a) next (c >>> 35)

theorem Prefix.advance {t c : Nat} (h : Prefix x n a m) (g : check w t n a m c=true) :
    Has (frame x t) 0 24 w ∧
    ∀b,b<t → ∀ i : Nat,i<2 → frame x b i=(evolve a b).testBit i := by
  induction t generalizing x n a m c with
  | zero =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [Ruler.origin]
    exact ⟨h.fixed.replace g.1 g.2,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ t ih =>
    rw [check,Bool.and_eq_true] at g
    have e := ih (h.step g.1) g.2
    constructor
    · rw [Nat.add_comm,Ruler.add]
      exact e.1
    intro b l i q
    cases b with
    | zero =>
      have z := (of_decide_eq_true (show decide _=true from g.1)).1
      rw [Ruler.origin,evolve,h.fixed i (by omega),Int.zero_add]
    | succ b =>
      rw [Nat.add_comm b,Ruler.add,Nat.add_comm 1 b,evolve]
      exact e.2 b (by omega) i q

end Rule30.HiddenTile.Holly.Home.Nine.Edge
