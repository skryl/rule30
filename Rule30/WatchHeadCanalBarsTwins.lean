import Rule30.WatchHeadCanalBarsDynamics

/-! On a high decoy, all previous local comparator words agree
with the marked execution. At the rejecting trial the complete
half-line through the register differs in one literal cell. -/
namespace Rule30.SparseTag.Square.Bars
open Cable.Duplex (Pair Program station ticks)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
set_option maxRecDepth 4500

variable (n : Nat) (xs : Bits) {w : Bits} {ps qs : Program} {p : Pair} {k : Nat}

theorem current (d : trials n xs w=ps++p::qs) (s : ps.length=k) :
    let y := board n xs w k
    let m := cell n xs.length k
    Cable.Duplex.Ready y m p ∧
    ∀x<m,y x=Cable.Duplex.panel (p::qs) m (Cable.Duplex.tail (K n xs) (prepared n xs)) x := by
  have g := schedule n xs w
  rw [d] at g
  have e := Cable.Duplex.advance ps (p::qs) _ _ (above n xs w) (Cable.Duplex.capped g)
  dsimp only [ticks,station] at e
  rw [s,installedAt,←d] at e
  have a : board n xs w k=run (sample n xs w) (9*k) := run_add ..
  rw [launchRow,Cable.Duplex.launch,installedAt] at a
  rw [←a] at e
  dsimp only [cell]
  rw [e,Cable.Duplex.board]
  refine ⟨?_,fun i h => if_pos h⟩
  rw [Cable.Duplex.panel]
  exact (Cable.Duplex.ready ..).below fun i h => if_pos h

theorem predecessor (k : Nat) (l : k<count n xs) (w : Bits) :
    Cable.Duplex.Ready (board n xs w k) (cell n xs.length k) (pair n xs w k) := by
  have g := List.take_append_drop k (trials n xs w)
  have v : k<(trials n xs w).length := by rw [length];exact l
  rw [List.drop_eq_getElem_cons v,atTrial n xs w k l] at g
  exact (current n xs g.symm (List.length_take_of_le (Nat.le_of_lt v))).1

private theorem band {x y : Row} {m : Int} {p : Pair} (a : Cable.Duplex.Ready x m p)
    (b : Cable.Duplex.Ready y m p) (hit : x m=y m) :
    ∀j,m-18≤j → j≤m → x j=y j := by
  intro j r t
  by_cases q : j=m
  · subst j;exact hit
  obtain ⟨u,rfl⟩ := (show ∃u : Nat,j=m-18+↑u from
    ⟨(j-(m-18)).toNat,by omega⟩)
  rw [←Center.word_bit x (m-18) (by omega : u<18),←Center.word_bit y (m-18) (by omega : u<18)]
  exact congrArg (fun w : Nat => w.testBit u) (a.trans b.symm)

variable (i : Nat) (z : Bool) (h : i<n) (v : valueAt n xs (defect n i z)=true)
include h v

theorem prior (k : Nat) (l : k<i+1) :
    let m := cell n xs.length k
    let x := board n xs (intact n) k
    let y := board n xs (defect n i z) k
    x m=true ∧ y m=true ∧
    ∀j,m-18≤j → j≤m → x j=y j := by
  have d := delayed n xs i h
  have a := predecessor n xs k (by omega) (intact n)
  have b := predecessor n xs k (by omega) (defect n i z)
  rw [usual n xs _ (.inl rfl),diagonal] at a
  rw [usual n xs _ (.inr ⟨i,h,z,rfl⟩),pointwise n i z h,decide_eq_true (by omega)] at b
  have f := intactRun n xs k (by omega)
  have g := (firstDrop n xs k i z h v (by omega)).mpr (by omega)
  refine ⟨f,g,?_⟩
  exact band a b (f.trans g.symm)

theorem single :
    let k := i+1
    let x := board n xs (intact n) k
    let y := edited n xs (defect n i z) k false
    ∀j≤cell n xs.length k,y j=x j := by
  have u := delayed n xs i h
  have a := current n xs (positivePairs n xs _ u) (long (i+1))
  have b := current n xs (negativePairs n xs i z h) (long (i+1))
  dsimp only at *
  intro j r
  by_cases s : j=cell n xs.length (i+1)
  · subst j
    rw [edited,flipCell,trial,if_neg (by unfold operand Cable.Duplex.site;simp;omega)]
    exact ((firstDrop n xs _ i z h v (by omega)).mpr (by omega)).trans (intactRun n xs _ (by omega)).symm
  have l : j<cell n xs.length (i+1) := by omega
  have t : operand n xs.length (i+1) false<cell n xs.length (i+1) := by
    unfold operand Cable.Duplex.site;simp;omega
  let ps := afterBits n xs (i+1)
  let y := Cable.Duplex.tail (K n xs) (prepared n xs)
  have e := congrFun (Cable.Duplex.flip (cell n xs.length (i+1)) (false,true) ps false y y) j
  have g : Cable.Duplex.site (cell n xs.length (i+1)) false<cell n xs.length (i+1) := t
  simp only [flipCell,trial,Cable.Duplex.board,Cable.Duplex.join,if_pos l,if_pos g] at e
  rw [edited,flipCell,trial,b.2 _ l,b.2 _ t,a.2 _ l]
  exact e

end Rule30.SparseTag.Square.Bars
