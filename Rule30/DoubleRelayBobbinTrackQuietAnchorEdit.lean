import Rule30.DoubleRelayBobbinTrackQuietAnchorLatch
import Rule30.DoubleRelayBobbinTrackQuietBeam

/-! Reversing a single raw report at the instant it is read leaves
the first resumed command alone. It flips the second resumed command
at its true date. At a locked report the same edit cancels all repeats. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def pin (k t : Nat) := clock.tap (k+2)+(t : Int)

def changed (x : Row) (k t : Nat) := Beam.veto x t (pin k t)

def altered (x : Row) (k t i u : Nat) :=
  run (changed x k t) (u-t) (clock.tap (i+1)+(u : Int))

theorem point (x : Row) (k t : Nat) :
    Rightmost (changed x k t) (run x t) (pin k t) := by
  refine ⟨by simp [changed,Beam.veto],fun i h => ?_⟩
  simp [changed,Beam.veto,Int.ne_of_gt h]

theorem edit (x : Row) (k : Nat) {t u : Nat} (l : t≤u) :
    altered x k t k u=ray x k u ∧ altered x k t (k+1) u= !ray x (k+1) u := by
  have h := (point x k t).after (u-t)
  rw [←run_add,Nat.add_sub_of_le l, pin,
    show clock.tap (k+2)+↑t+↑(u-t)=clock.tap (k+2)+↑u by omega] at h
  have a : clock.tap (k+2)<clock.tap (k+1) := clock.decrease (k+1)
  exact ⟨h.2 _ (by omega),Bool.eq_not_of_ne h.1⟩

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem resumed (k r : Nat) :
    let t := time k (hands p w.length X k) r
    let b := altered X k t k (command p w.length X k r)
    let q := advance p k (hands p w.length X k) b
    b=bit p w.length X k ∧ q=hands p w.length X (k+1) ∧
      altered X k t (k+1) (commandTime (k+1) q r)= !bit p w.length X (k+1) := by
  let t := time k (hands p w.length X k) r
  have a : t≤command p w.length X k r :=
    Nat.le_of_lt (bracket _ _ (Nat.lt_succ_self r)).1
  have b := Nat.le_trans a (weak p w.length X r (Nat.le_succ k))
  have u := (edit X k a).1.trans (reads p w k r)
  dsimp only
  change altered X k t k _ = _ ∧ _
  rw [u]
  have g : advance p k (hands p w.length X k) (bit p w.length X k)=
      hands p w.length X (k+1) := rfl
  rw [g]
  exact ⟨rfl,rfl,(edit X k b).2.trans (congrArg (!·) (reads p w (k+1) r))⟩

variable (c : Weave.Table)
local notation "W" => Weave.input w
local notation "Y" => board W
local notation "Q" => Weave.program c
local notation "V" => visit Q (List.length W) Y

theorem cancel {j r : Nat} (h : pulse Q (List.length W) Y j r=true) (n : Nat) :
    let t := date Q (List.length W) Y j r
    let d := 2^(V j+3)*n
    run (changed Y (V j) t) d (pin (V j) t+↑d)=false := by
  have u := recurring c w h n
  dsimp only at u ⊢
  have g := ((point Y (V j) (date Q (List.length W) Y j r)).after
    (2^(V j+3)*n)).1
  rw [←run_add,pin,u] at g
  exact Bool.eq_false_iff.mpr g

theorem live {j r : Nat} (h : pulse Q (List.length W) Y j r=false) :
    V j+8≤V (j+1) ∧ ((V j)%8=0 ∨ (V j)%8=4) := by
  have z : line Q W (V j)≠[] := fun e => Bool.false_ne_true
    (h.symm.trans ((stopped c w j r).mpr e))
  have a := Fifo.phase z
  change (Fifo.config Q W (arrival Q W (2*j))).phase=_ at a
  rw [reached,show CTS.initial Q W=Weave.start c (false,w) from rfl,Weave.at_round] at a
  have b := (boundary Q W (2*j)).2
  rw [at_round,Weave.length] at b
  have e : (Weave.state c (false,w) j).2≠[] := by
    change line Q W (arrival Q W (2*j))≠[] at z
    rwa [at_round,Ne,Weave.empty] at z
  constructor
  · have g := step Q W (2*j+1)
    have := List.length_pos_iff.mpr e
    change arrival Q W (2*j)+8≤arrival Q W (2*(j+1))
    rw [Nat.mul_succ]
    exact Nat.le_trans (by omega : _≤arrival Q W (2*j+1)) g
  have u : (Weave.slot (Weave.state c (false,w) j).1).val=V j%8 :=
    congrArg Fin.val a
  rw [←u]
  cases (Weave.state c (false,w) j).1 <;> decide

private theorem arm {P : Word} {k : Nat} (h : k%8=0 ∨ k%8=4) :
    Fifo.table (Shape.table P) (k+1) ≠ [] := by
  have e : (k+1)%8=1 ∨ (k+1)%8=5 := by omega
  rcases e with e|e
  · have a : Fifo.cursor (Shape.table P) (k+1)=⟨1,by change 1<8;decide⟩ := Fin.ext e
    rw [Fifo.table,a]
    exact List.cons_ne_nil _ _
  have a : Fifo.cursor (Shape.table P) (k+1)=⟨5,by change 5<8;decide⟩ := Fin.ext e
  rw [Fifo.table,a]
  change Weave.middle (((P.map some++[none])++[])++[])≠[]
  rw [List.append_nil,List.append_nil,Weave.middle,List.flatMap_append]
  simp [Weave.record]

private theorem reroute {p : CTS.Program} {k : Nat} {s : Hands} {b : Bool}
    (h : Fifo.table p k≠[]) :
    (advance p k s (!b)).extent≠(advance p k s b).extent := by
  cases b <;> simp [advance,h]

theorem dispatch (P : Word) {j r : Nat}
    (h : pulse (Shape.table P) (List.length W) Y j r=false) :
    let p := Shape.table P
    let k := visit p (List.length W) Y j
    let t := date p (List.length W) Y j r
    let q := hands p (List.length W) Y k
    let b := altered Y k t k (commandTime k q r)
    let u := advance p k q b
    let f := altered Y k t (k+1) (commandTime (k+1) u r)
    k+1<visit p (List.length W) Y (j+1) ∧ u=hands p (List.length W) Y (k+1) ∧
      (advance p (k+1) u f).extent≠(hands p (List.length W) Y (k+2)).extent := by
  obtain ⟨e,a⟩ := live w (machine P).compile h
  let k := visit (Shape.table P) (List.length W) Y j
  obtain ⟨_,u,f⟩ := resumed (Shape.table P) W k r
  change k+8≤visit (Shape.table P) (List.length W) Y (j+1) at e
  refine ⟨Nat.lt_of_lt_of_le (by omega : k+1<k+8) e,u,?_⟩
  change (advance _ _ _ _).extent≠(advance (Shape.table P) (k+1)
    (hands (Shape.table P) (List.length W) Y (k+1))
    (bit (Shape.table P) (List.length W) Y (k+1))).extent
  rw [←u]
  exact f.symm ▸ reroute (b:=bit (Shape.table P) (List.length W) Y (k+1)) (arm a)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
