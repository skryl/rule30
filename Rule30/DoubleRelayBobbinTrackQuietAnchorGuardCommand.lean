import Rule30.DoubleRelayBobbinTrackQuietAnchorGuardLoss

/-! At an empty opening, all remaining command spans are empty.
For a live X word, an edit on report i first reverses the command
at offset 7-i. Its explicit command date uses only earlier readings. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

def resumed (p : CTS.Program) (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index) :
    Nat → Hands
  | 0 => s
  | n+1 =>
    let h := resumed p x k s r i n
    let t := commandTime (k+n) h (block r)
    advance p (k+n) h (fault x k s r i (k+n) t)

theorem after_stamp (k r n : Nat) (i : Index) :
    stamp k (hands p w.length X k) r i ≤ command p w.length X (k+n) (block r) :=
  Nat.le_trans (Nat.le_of_lt (bracket _ _ (Nat.lt_succ_self r) i i).1)
    (weak _ _ _ _ (Nat.le_add_right _ _))

theorem before (k r n : Nat) (i : Index) (l : n<rank i) :
    fault X k (hands p w.length X k) r i (k+n) (command p w.length X (k+n) (block r)) =
      bit p w.length X (k+n) := by
  rw [preserved _ _ _ _ _ (Nat.add_lt_add_left l k) (after_stamp p w k r n i),reads]

theorem unaffected (k r n : Nat) (i : Index) (l : n≤rank i) :
    resumed p X k (hands p w.length X k) r i n=hands p w.length X (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resumed,ih (by omega),Nat.add_succ,hands]
    exact congrArg (advance p (k+n) _) (before p w k r n i l)

theorem first_change (k r : Nat) (i : Index) :
    let s := hands p w.length X k
    let u := resumed p X k s r i (rank i)
    let t := commandTime (source k i) u (block r)
    fault X k s r i (source k i) t= !bit p w.length X (source k i) := by
  dsimp only
  rw [unaffected p w k r _ i (Nat.le_refl _)]
  exact (redirect _ _ _ _ _ (after_stamp p w k r (rank i) i)).trans
    (congrArg (!·) (reads p w _ _))

private theorem different (p : CTS.Program) (k : Nat) (s : Hands) (b : Bool) :
    advance p k s (!b)≠advance p k s b := by
  intro e
  have d := congrArg Hands.extent e
  have t := congrArg Hands.elapsed e
  have w : HiddenTile.Ivy.Fifo.table p k=[] := by
    cases b <;> simpa [advance] using d
  have a := Nat.two_pow_pos k
  cases b <;> simp [advance,w,skip,number] at t <;> omega

theorem divergence (k r : Nat) (i : Index) :
    resumed p X k (hands p w.length X k) r i (rank i+1)≠
      hands p w.length X (source k i+1) := by
  have h := first_change p w k r i
  dsimp only [source] at h ⊢
  rw [resumed,h,unaffected p w k r _ i (Nat.le_refl _)]
  exact different p (source k i) _ (bit p w.length X (source k i))

variable (c : Weave.Table)
local notation "A" => Weave.input w
local notation "Y" => board A
local notation "Q" => Weave.program c
local notation "V" => visit Q (List.length A) Y

theorem halted {j r : Nat} (h : pulse Q (List.length A) Y j r=true) (n : Nat) :
    V (j+n+1)=V (j+n) :=
  (stationary c w _ r).mp (persistent c w h n r)

theorem active {j r : Nat} (h : pulse Q (List.length A) Y j r=false) (i : Index) :
    source (V j) i < V (j+1) ∧
    resumed Q Y (V j) (hands Q (List.length A) Y (V j)) r i (rank i+1)≠
      hands Q (List.length A) Y (source (V j) i+1) := by
  have a := (live w c h).1
  have b := (range i).2
  exact ⟨by unfold source;omega,divergence _ _ _ _ _⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
