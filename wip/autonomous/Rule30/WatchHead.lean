import Rule30.WatchRayCompare

/-!
A moving rightward read followed by a finite motion program.
The accepted words all have the same effective symbols before the
read. The exit may be any supplied left rail.
-/
namespace Rule30.Watched.Control.Motion.Head

open FeedRail Vault
open Vault.Ray (wire walk readout slide)
open Fifteen.Relay.Cycle (Same)

theorem slide_same {p q : Rail} {k : Nat} (e : Same p q k) (x : Nat) :
    Same (slide p x) (slide q x) k := by
  have f (i : Nat) (l : i≤k) :
      pairs p (x.testBit 0,x.testBit 1) i=pairs q (x.testBit 0,x.testBit 1) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,pairs,e i l,ih (by omega)]
  intro i l
  exact congrArg Prod.fst (f (i+1) l)

theorem wire_same {p q : Rail} {k : Nat} (e : Same p q k) (x n : Nat) :
    Same (wire x n p) (wire x n q) k := by
  induction n generalizing p q with
  | zero => exact e
  | succ n ih => exact ih (slide_same e _)

structure Block where
  steps : Nat
  span : Nat
  route : Rail → Rail
  update : Nat → Nat
  good : Nat → Prop
  pace : span≤steps
  extend : ∀ {p q : Rail} {k : Nat}, Same p q k → Same (route p) (route q) (span+k)
  done : ∀ {x : Nat}, good x → ∀ p : Rail,
    frame (build (route p) x) steps span=build p (update x)

namespace Block

def nil : Block where
  steps := 0
  span := 0
  route := id
  update := id
  good _ := True
  pace := Nat.le_refl _
  extend := by intro p q k e;rw [Nat.zero_add];exact e
  done := by intro x h p;exact Vault.reset _

def next (a b : Block) : Block where
  steps := a.steps+b.steps
  span := a.span+b.span
  route p := a.route (b.route p)
  update x := b.update (a.update x)
  good x := a.good x ∧ b.good (a.update x)
  pace := Nat.add_le_add a.pace b.pace
  extend := by
    intro p q k e
    rw [Nat.add_assoc]
    exact a.extend (b.extend e)
  done := by
    intro x h p
    rw [←frames,a.done h.1,b.done h.2]

def chain (bs : List Block) := bs.foldr next nil

theorem chain_append (as bs : List Block) : chain (as++bs)=(chain as).next (chain bs) := by
  induction as with
  | nil =>
    cases e : chain bs
    simp [chain] at *
    rw [e]
    simp [next,nil]
  | cons a as ih =>
    change a.next (chain (as++bs))=(a.next (chain as)).next (chain bs)
    rw [ih]
    simp [next,Nat.add_assoc,and_assoc]

def scan (x n : Nat) (m : Program) (pos : n≤width m)
    (fit : width m≤n+n+time m) : Block where
  steps := n+time m
  span := width m-n
  route p := wire x n (compile m p)
  update y := result m (walk y n)
  good y := (∀ u<n, readout y u=readout x u) ∧ legal m (walk y n)=true
  pace := by omega
  extend := by
    intro p q k e
    have h := wire_same (Loop.extend e m) x n
    exact fun i l => h i (by omega)
  done := by
    intro y h p
    have a := Ray.across y n (compile m p)
    rw [Ray.common h.1] at a
    have f := depart h.2 p
    rw [source,←a] at f
    rw [frame,run_add]
    have z (r : Row) :
        run r n=shift n (Diagonal.Packets.Ground.right r n) := by
      funext j
      rw [shift,Diagonal.Packets.Ground.right,show j-↑n+↑n=j by omega]
    rw [z,moved,←shifts,show n+(width m-n)=width m by omega]
    exact f

end Block
end Rule30.Watched.Control.Motion.Head
