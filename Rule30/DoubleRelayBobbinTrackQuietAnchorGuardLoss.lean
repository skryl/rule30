import Rule30.DoubleRelayBobbinTrackQuietAnchorGuard

/-! Diagnostics are taken from west to east. Flipping one outgoing
report cell suppresses that entire ray but never changes a later
report in the same group. All dates precede the command span. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def block (r : Nat) := 1024*(r+1)

theorem ordered (k : Nat) (s : Hands) (r : Nat) {i j : Index} (e : i<j) :
    stamp k s r i<stamp k s r j := by
  have a := (calibrated k i).1
  have b : i.val<j.val := e
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

theorem bracket (k : Nat) (s : Hands) {r t : Nat} (e : r<t) (i j : Index) :
    stamp k s r i < commandTime k s (block r) ∧ commandTime k s (block r)<stamp k s t j := by
  have a := (calibrated k i).1
  rw [command_formula,stamp,stamp,block]
  constructor <;> exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)) _

theorem inside (p : CTS.Program) (w : Word) (n k : Nat) {r t : Nat} (e : r<t)
    (i j : Index) (a : visit p w.length (board w) n≤k)
    (b : k≤visit p w.length (board w) (n+1)) :
    let x := board w
    let probe := fun m =>
      let h := visit p w.length x m
      stamp h (hands p w.length x h)
    probe n r i<command p w.length x k (block r) ∧
      command p w.length x k (block r)<probe (n+1) t j :=
  ⟨Nat.lt_of_lt_of_le (bracket _ _ e i j).1 (weak _ _ _ _ a),
    Nat.lt_of_le_of_lt (weak _ _ _ _ b) (bracket _ _ e i j).2⟩

def fault (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index) (h u : Nat) :=
  altered x (source k i-1) (stamp k s r i) h u

theorem redirect (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index)
    {u : Nat} (l : stamp k s r i≤u) :
    fault x k s r i (source k i) u= !ray x (source k i) u := by
  have d : 0<source k i := by have := range i;unfold source;omega
  have a := (edit x (source k i-1) l).2
  rw [Nat.sub_add_cancel d] at a
  exact a

theorem preserved (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index)
    {h u : Nat} (a : h<source k i) (l : stamp k s r i≤u) :
    fault x k s r i h u=ray x h u := by
  let t := stamp k s r i
  have g := (point x (source k i-1) t).after (u-t)
  have d : source k i-1+2=source k i+1 := by omega
  have e := clock.decreasing (show h+1<source k i+1 by omega)
  rw [←run_add,Nat.add_sub_of_le l,pin,d] at g
  exact g.2 _ (by unfold t;omega)

theorem reversed (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index) :
    fault x k s r i (source k i) (stamp k s r i)= !sample x k s r i :=
  redirect _ _ _ _ _ (Nat.le_refl _)

theorem restored (x : Row) (k : Nat) (s : Hands) (r : Nat) {i j : Index} (d : i<j) :
    fault x k s r i (source k j) (stamp k s r j)=sample x k s r j := by
  apply preserved _ _ _ _ _ _ (Nat.le_of_lt (ordered k s r d))
  unfold source rank
  have : i.val<j.val := d
  omega

def repeatAt (k : Nat) (s : Hands) (r n : Nat) (i : Index) :=
  stamp k s r i+2^(k+13)*n

theorem cycle (k : Nat) (s : Hands) (r n : Nat) (i : Index) :
    repeatAt k s r n i=stamp k s (r+n) i := by
  rw [repeatAt,stamp,stamp,Nat.pow_add,Nat.mul_assoc (2^k) (2^13),Nat.add_assoc,←Nat.mul_add]
  congr 2
  omega

theorem recovery (c : Weave.Table) (w : Word) (j r n : Nat) {i z : Index} (d : i<z)
    (h : pulse (Weave.program c) (Weave.input w).length (board (Weave.input w)) j r=true) :
    let p := Weave.program c
    let a := Weave.input w
    let x := board a
    let k := visit p a.length x j
    let s := hands p a.length x k
    let f := fault x k s r i
    f (source k i) (repeatAt k s r n i)=false ∧
      f (source k z) (repeatAt k s r n z)=true := by
  let p := Weave.program c
  let a := Weave.input w
  let x := board a
  let k := visit p a.length x j
  let s := hands p a.length x k
  have u : stamp k s r i ≤ repeatAt k s r n i := Nat.le_add_right _ _
  have v : stamp k s r i ≤ repeatAt k s r n z :=
    Nat.le_trans (Nat.le_of_lt (ordered k s r d)) (Nat.le_add_right _ _)
  have e : source k z<source k i := by
    have : i.val<z.val := d
    unfold source rank
    omega
  have a' (m : Index) : ray x (source k m) (repeatAt k s r n m)=true := by
    rw [cycle]
    exact (high c w j (r+n) m).trans (persistent c w h 0 (r+n))
  exact ⟨by rw [redirect _ _ _ _ _ u,a']; rfl,(preserved x k s r i e v).trans (a' z)⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
