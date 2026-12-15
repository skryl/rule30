import Rule30.DoubleRelayChoiceBoard

/-!
One local label decoder for all four instruction checkpoints. The
two adjacent phase bits and the selector are part of the present row.
A change to the selector at tick four reroutes all three later labels.
-/
namespace Rule30.Two.Choice
open Recurrent Recurrent.Line Packet Plan.Packed

/-- Reads at most four of nine sites in the interval c−9 through c+75.
At instruction times it needs the launch location but no phase input. -/
def label (z : Row) (c : Int) : PC :=
  if z (c+28) then
    if z (c+27) then
      let g := !z (c+75)
      .other g (if g then z (c-2) else z (c-8))
    else
      let g := z (c+74)
      .spare g (if g then z (c-5) else !z (c-9))
  else if z (c+27) then .test (!z (c+73)) else .entry (z (c+74))

theorem local_label {x y : Row} {c b : Int}
    (h : ∀ i : Int, -9≤i → i≤75 → x (c+i)=y (b+i)) :
    label x c=label y b := by
  simp only [label,Int.sub_eq_add_neg,h 28 (by decide) (by decide),h 27 (by decide) (by decide),
    h 75 (by decide) (by decide),h 74 (by decide) (by decide),h 73 (by decide) (by decide),
    h (-2) (by decide) (by decide),h (-8) (by decide) (by decide),
    h (-5) (by decide) (by decide),h (-9) (by decide) (by decide)]

theorem here (r : Row) (n d t : Nat) :
    label (run (board r n d) t) (center n d)=label (run r t) 0 := by
  apply local_label
  intro i _ _
  rw [positioned,Int.zero_add]

private def packed (w : Nat) (l : Int) : Row := fun i => w.testBit (i-l).toNat

private theorem readPacked {r : Row} {l : Int} {m w : Nat} (h : Has r l m w) (p : l≤ -9)
    (q : 75<l+m) : label r 0=label (packed w l) 0 := by
  apply local_label
  intro i lo hi
  have v := h (i-l).toNat (by omega)
  rw [show l+↑(i-l).toNat=i by omega] at v
  rw [Int.zero_add]
  exact v.symm

private def emitted (v w g e : Bool) :=
  let z := evolve (checkWord v w g) 4
  if e then z ^^^ (1 <<< 87) else z

private theorem verify (v w g e : Bool) :
    let z := emitted v w g e
    let p := g ^^ e
    let b := if p then w else !v
    label (packed (checkWord v w g) (-19)) 0=.entry g ∧
    label (packed (evolve z 1) (-14)) 0=.test p ∧
    label (packed (evolve z 2) (-13)) 0=.spare p b ∧
    label (packed (evolve z 3) (-12)) 0=.other p b := by
  decide +revert +kernel

variable {r : Row} {n d x y : Nat} {g : Bool}

theorem Ready.labels (a : Ready r n x y g d) (e : Bool) :
    let z := Far.emit r e
    let p := g ^^ e
    label r 0=.entry g ∧
    label (run z 1) 0=.test p ∧
    label (run z 2) 0=.spare p (firstEmpty x y p) ∧
    label (run z 3) 0=.other p (firstEmpty x y p) := by
  have b := a.command.append a.legal.data
  have u := b.after (m:=113) 4 (by decide)
  have h : Has (Far.emit r e) (-15) 113 (emitted (decide (x≠0)) (decide (y=0)) g e) := by
    cases e
    · exact u
    exact changed u 87
  obtain ⟨j,k,l,m⟩ := verify (decide (x≠0)) (decide (y=0)) g e
  have v : firstEmpty x y (g ^^ e)=(if g ^^ e then decide (y=0) else !decide (x≠0)) := by
    cases g ^^ e <;> simp [firstEmpty]
  dsimp only
  rw [v]
  exact ⟨(readPacked b (by decide) (by decide)).trans j,
    (readPacked (h.after (m:=100) 1 (by decide)) (by decide) (by decide)).trans k,
    (readPacked (h.after (m:=100) 2 (by decide)) (by decide) (by decide)).trans l,
    (readPacked (h.after (m:=100) 3 (by decide)) (by decide) (by decide)).trans m⟩

theorem Ready.located (a : Ready r n x y g d) :
    let z := board r n d
    let c := center n d
    label z c=(entry x y g).pc ∧ label (run z 5) c=(head x y g).pc ∧
    label (run z 6) c=(spare x y g).pc ∧ label (run z 7) c=(other x y g).pc := by
  have u := a.labels false
  simp only [Far.emit,if_neg (by decide : ¬false=true),Bool.xor_false,← run_add] at u
  dsimp only
  rw [here,here,here]
  exact ⟨(here _ _ _ 0).trans u.1,u.2⟩

end Rule30.Two.Choice
