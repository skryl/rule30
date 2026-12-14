import Rule30.Quad.GliderBranchInlet
import Rule30.Quad.GliderTallySeed

/-!
An incoming selector starts an arithmetic segment with count zero
or one. All such segments expose the same two boundary cells until
their arrival. This permits an independent continuation below them.
-/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet
open Tally (Card Op Bank Program Stream Machine Mark deck phase)
open Table (Stable)

def cards (p : Program) : Stream
  | 0 => .gain
  | i+1 => deck p i

def headTime (q : Bool) := 750+23*q.toNat
def lead (q : Bool) := 2682+46*q.toNat
def baseTime (n : Nat) := 2682+3864*n
def edge (j : Int) (n : Nat) := j-3518-5048*↑n

structure Entry (x : Row) (j : Int) (q : Bool) (p : Program) : Prop where
  selector : Table.Port x j q
  key : Has x (j-994) 994 header
  store : Bank x (j-994) 32 (cards p)

variable {x : Row} {j : Int} {q : Bool} {p : Program} {s : Stream} {r n i t : Nat}

theorem follow (h : Bank x j r s) (g : Stable x j (44+r) t) :
    Bank (frame x t) j (r+t) s := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun i hi => g i (by omega))).move
    rw [Tally.clock,←Nat.add_assoc]
    exact g _ (by omega)

theorem below (h : Bank x j r s) (g : Stable x j (44+r) t) (i : Nat) :
    Stable x (j-2524*↑i) (44+r) t := by
  cases i with
  | zero => simpa using g
  | succ i =>
    intro k hk
    have a := follow h (t:=k) (fun m hm => g m (by omega))
    have u := Tally.seam (a i)
    rw [Tally.clock,←Nat.add_assoc,
      show Tally.slot j i=j-2524*↑(i+1:Nat) by unfold Tally.slot;omega] at u
    exact u

theorem chain (h : Stable x j 76 t) (e : (32+t)%23=0)
    (g : Stable (frame x t) j 44 r) : Stable x j 76 (t+r) := by
  apply h.append
  intro i hi
  rw [show 76+t+i=44+(32+t+i) by omega]
  change Has _ _ _ (Tally.clock (32+t+i))
  rw [Tally.clock_eq (s:=i) (by omega)]
  exact g _ hi

theorem Entry.start (h : Entry x j q p) :
    Stable x (j-994) 76 (headTime q) ∧
      Machine (frame x (headTime q)) (j-994) q (cards p) := by
  have a : Table.Port x (j-994+994) q := by rw [Int.sub_add_cancel];exact h.selector
  obtain ⟨b,c⟩ := launch q (h.key.append a)
  rw [inlet,outlet,Nat.add_sub_cancel_left] at b c
  exact ⟨b,c,(follow h.store b).align (by cases q <;> decide)⟩

theorem rest (p : Program) : Tally.rest (cards p) 1=deck p := by
  funext i
  rw [Tally.rest,Nat.add_comm]
  rfl

theorem Entry.counted (h : Entry x j q p) :
    Stable x (j-3518) 76 (lead q) ∧
      Machine (frame x (lead q)) (j-3518) false (deck p) := by
  obtain ⟨a,b⟩ := h.start
  have k := b.step
  rw [rest] at k
  rw [show j-3518=j-994-2524 by omega,
    show lead q=headTime q+Tally.duration (cards p 0) q by cases q <;> rfl]
  constructor
  · have e := below h.store a 1
    rw [Int.natCast_one,Int.mul_one] at e
    exact chain e (by cases q <;> decide) k.quiet
  rw [add]
  exact k.ready

theorem Entry.pass (h : Entry x j q p) (i : Nat) :
    Stable x (edge j i) 76 (lead q+Tally.elapsed p i) ∧
      Machine (frame x (lead q+Tally.elapsed p i)) (edge j i) false (deck (Tally.tail p i)) := by
  obtain ⟨a,b⟩ := h.counted
  have g := b.run i
  have d : Bank x (j-3518) 32 (deck p) := by
    have u := h.store.tail
    rwa [rest,show j-994-2524=j-3518 by omega] at u
  have e := below d a (2*i)
  rw [show j-3518-2524*↑(2*i)=edge j i by unfold edge;omega] at e
  rw [add]
  exact ⟨chain e (by cases q <;> decide) g.quiet,g.ready⟩

/-- The seam immediately above the continuation. The first
unmatched high marker will only be used after the comparison. -/
def Boundary (x : Row) (j : Int) (b : Bool) :=
  x j=false ∧ x (j+1)=(!b)

structure Signal (x : Row) (j : Int) (t : Nat) (b : Bool) : Prop where
  quiet : Stable x j 76 t
  test : Boundary (frame x t) j b

theorem Entry.compare (h : Entry x j q p)
    (e : (q.toNat : Int)+Tally.count p i=↑n) :
    Signal x (edge j i) (baseTime i) (n==0) := by
  obtain ⟨a,b⟩ := h.pass i
  have f : lead q+Tally.elapsed p i=baseTime i+46*n := by
    have := Tally.offset p i
    unfold lead baseTime;omega
  rw [f] at a b
  refine ⟨fun k hk => a k (by omega),?_⟩
  cases n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at b
    exact ⟨b.mark.bits.1,b.mark.bits.2.1⟩
  | succ n =>
    have g := a (baseTime i) (by omega)
    rw [Table.line_eq (s:=44) (by unfold baseTime;omega)] at g
    have c := g 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at c
    exact ⟨c.symm.trans (by decide),(g 1 (by decide)).symm.trans rfl⟩

end Rule30.Quad.Glider.Branch
