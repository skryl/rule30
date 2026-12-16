import Rule30.ForwardLoomTandem

/-! The candidate eastern values are proof terms for forward
evolution. The physical seed starts with the same 106 in every
case, regardless of the trial or continuation. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched Watched.Control
open Rejoin (Plan control fits sweep visit)

def stock (b c : Bool) := Recall.awake (load b c) 48
def gate (b c : Bool) := sweep front (stock b c)
def offer (b c : Bool) := tick false (gate b c)

def older (s : Trial) :=
  let x := offer s.leftIn s.rightIn
  if s.early then Recall.toggle x 1 else x

def written (s : Trial) := tick true (older s)
def away (s : Trial) := sweep gap (written s)
def arrive (s : Trial) := sweep back (away s)
def join (s : Trial) := tick true (arrive s)
def inputs (s : Trial) :=
  if s=.cutLeft then Recall.toggle (join s) 0 else
  if s=.cutRight then Recall.toggle (join s) 1 else join s

def answer (s : Trial) := tick true (inputs s)
def state (s : Trial) := sweep tail (answer s)

theorem prepare (b c : Bool) : Prefix (load b c) true (2*b.toNat+2*c.toNat) := by
  have u := (entered 0).waiting 2
  have pair {v n} (h : Prefix v true n) (d : Bool) :
      Prefix (v++[d,d]) true (n+2*d.toNat) := by
    have a := h.snoc (b:=d) (by cases d <;> rfl)
    have z := a.snoc (b:=d) (by cases d <;> rfl)
    rw [List.append_assoc] at z
    cases d
    · exact z
    rw [show n+2*true.toNat=n+true.toNat+true.toNat by omega]
    exact z
  have g := pair ((pair u b).waiting 1) c
  rw [Nat.zero_add] at g
  exact g

theorem lengths :
    front.length=68 ∧ gap.length=24 ∧ back.length=35 ∧ tail.length=57 := by
  simp [front,gap,back,tail,mask]

end Rule30.ForwardLoom.Tandem
