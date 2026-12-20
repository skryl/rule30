import Rule30.TrackSpoolBellHold

/-! The vertical and horizontal tests operate on the same rows. The
spatial pattern is a Detector in the standard simulation interface. -/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open Five
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000

def codeword (u : Count) :=
  (List.range 5).map fun j => exposed u (11+j) 4

theorem coded (u : Count) : codeword u=(Clear.Mode.label u.val).band.map some := by
  cases u <;> decide +kernel

theorem horizontal {x : Row} {s : Nat} {z : Int} {u : Count}
    (h : Panel x s z u) (p : z-11+↑(s+19:Nat)=0) :
    Clear.strip (run x (s+19))=(Clear.Mode.label u.val).band := by
  have g (j : Nat) (a : j<5) : exposed u (11+j) 4=some (run x (s+19) (1-↑j)) := by
    rw [recovered h 19 4 _ rfl (by omega),Cross.raw]
    congr 2;omega
  have a := coded u
  change [exposed u (11+0) 4,exposed u (11+1) 4,exposed u (11+2) 4,
    exposed u (11+3) 4,exposed u (11+4) 4]=_ at a
  rw [g 0 (by decide),g 1 (by decide),g 2 (by decide),g 3 (by decide),g 4 (by decide)] at a
  have t : (Clear.strip (run x (s+19))).map some=(Clear.Mode.label u.val).band.map some := a
  cases k : Clear.Mode.label u.val <;>
    rw [k] at t <;>
    simpa [Clear.strip,Clear.Mode.band] using t

theorem fixed {r v : Nat} {bs : Word} (ne : bs≠[]) (a : 0<r)
    (h : Second.span r*bs.length≤v) :
    Clear.detector.eventually (start r v bs) ↔ 0<bs.count false := by
  constructor
  · rintro ⟨t,p⟩
    apply Classical.byContradiction;intro k
    rw [Clear.cells,start,Second.load,Clear.uniform _ _ (by omega)] at p
    exact Pulse.quiet _ _ _ p
  intro k
  let z := position r v bs.length
  have f := finalPanel (n:=0) (Five.ordinary h z) ne a
  rw [Nat.zero_add] at f
  have g := horizontal f (placed _ _ _)
  have l : (Count.label (bs.count false)).val≠0 := by
    have q := Count.fresh (bs.count false)
    rw [decide_eq_false (by omega)] at q
    generalize Count.label (bs.count false)=u at q ⊢
    cases u <;> first | decide | revert q;decide
  rw [Clear.Mode.label,if_neg l] at g
  split at g
  · exact ⟨_,(Clear.odd g).2⟩
  exact ⟨Second.time v+19+1,(Clear.even g).2⟩

theorem standard {d : Nat} {bs : Word} (n : Nat) (h : Valid d bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔
      Clear.detector.eventually ((waitFor d n).row bs) := by
  rw [seed,source h,fixed h.1 (by have := Depth.tall d;omega) (by unfold base;omega)]

end Rule30.TrackSpool.Bell
