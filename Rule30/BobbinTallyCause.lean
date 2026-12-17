import Rule30.BobbinTallyChain

/-! Source interventions at arbitrary returning rounds. Starting with
the same generated queue one can replace just the original operands.
One can then replace just the generated intermediate signals, either
on the original branch or on any of the changed branches. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def reports (x : Word) (j r n m : Nat) :=
    ∀i≤r,Write x (j+readout r n i) 2 (decide (m=i))

def trial (x : Word) (j r n m : Nat) (c : Bool) :=
  let u := line source x j
  marked u (pins r n) (answer n m c) ∧
  writes x j (pins r n) (answer n m c) ∧
  reports x (j+u.length) r n (m+c.toNat) ∧
  ∀z : Word,z.length=span n →
    let v := patch u (pins r n) z
    (∃y,line source y j=v) ∧
    ∀y,line source y j=v →
      writes y j (pins r n) z ∧ reports y (j+u.length) r n (total z)

def possible (x : Word) (j r n : Nat) (c : Bool) (a : Word) :=
  let u := line source x j
  marked u (operands r n) a ∧
  writes x j (operands r n) a ∧
  trial x (j+u.length) r n (total a) c ∧
  ∀b : Word,b.length=n →
    let v := patch u (operands r n) b
    (∃y,line source y j=v) ∧
    ∀y,line source y j=v →
      writes y j (operands r n) b ∧ trial y (j+u.length) r n (total b) c

variable {a b x u : Word} {c : Bool} {j r n m : Nat} {w : Tape}

theorem second (e : phase j=4) (g : pre u c r n m) (h : m≤n) (l : span n≤r)
    (q : line source x j=page r n u w) : trial x j r n m c := by
  have f := middleReads g h l w
  have t := finish e g h l (names n m c) (q.trans (identity f).symm)
  have a := t.2.2
  rw [amount h] at a
  unfold trial
  rw [q]
  refine ⟨f,t.1,a,?_⟩
  intro z p
  refine ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,?_⟩
  intro y d
  have s := finish e g h l p d
  exact ⟨s.1,s.2.2⟩

theorem first (e : phase j=4) (h : b.length=a.length) (l : span a.length≤r)
    (q : line source x j=patch (entry r c a w) (operands r a.length) b) :
    writes x j (operands r a.length) b ∧
    trial x (j+(entry r c a w).length) r a.length (total b) c := by
  obtain ⟨f,g,u,p,s⟩ := advances e h q
  exact ⟨f,second g p (Nat.le_trans (bound _) (Nat.le_of_eq h)) l s⟩

theorem cause (e : phase j=4) (l : span a.length≤r) (q : line source x j=entry r c a w) :
    possible x j r a.length c a := by
  have f := entryReads r c a w
  have t := first e rfl l (q.trans (identity f).symm)
  unfold possible
  rw [q]
  exact ⟨f,t.1,t.2,fun _ b => ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,fun _ d => first e b l d⟩⟩


end Rule30.ForwardLoom.Bobbin.Trit.Tally
