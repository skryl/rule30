import Rule30.HiddenTileSweepChain

/-! Fixed 728-bit and 26-bit tails before an arbitrary sequence
of comparisons with unconditional rearming. The terminal field
sets the initial phase by the full duration. -/
namespace Rule30.HiddenTile.Sweep
open Curtain (Query top time model port clockPair detector)
open Restart (Bits gap edge)
open Siren (Before rewindBefore base aligned endRow)

theorem west (rs : List Query) (t : Nat) :
    Before (chain (t+duration rs) rs) (-66*↑(duration rs)) t := by
  induction rs generalizing t with
  | nil =>
    intro i hi
    rw [chain,endRow,if_pos (by rw [duration] at hi;omega),duration]
    rfl
  | cons a rs ih =>
    let r := time a.threshold a.word.length
    let d := loss a.threshold
    let m := Siren.width rs
    let y := chain (t+r+9*d+gap m+duration rs) rs
    have u : Before y (-66*↑(duration rs)) (t+r+9*d+gap m) := ih _
    have l : 0≤top m := Siren.positive rs
    have f := rewindBefore (j:=top m) (Restart.pause m) (by omega) (by omega) u
    have z : Before (model m y) (-66*↑(duration rs)-66*↑(gap m)) (t+r+9*d) := by
      intro i hi
      rw [model,if_pos (by unfold edge;unfold top at l;omega)]
      exact f i hi
    have v := rewindBefore (j:=edge m) (tone m d) (by omega)
      (by unfold edge;unfold top at l;omega) z
    have h : Before (coat m d y)
        (-66*↑(duration rs)-66*↑(gap m)-66*↑(9*d)) (t+r) := by
      intro i hi
      rw [coat,if_pos (by unfold lower edge;unfold top at l;omega)]
      exact v i hi
    have g := rewindBefore (j:=0) clockPair (by omega) (by omega) h
    rw [duration,show period a rs=r+9*d+gap m by rfl,
      show t+(r+9*d+gap m+duration rs)=t+r+9*d+gap m+duration rs by omega]
    intro i hi
    rw [chain,plant,if_pos (by unfold port;unfold r at hi;omega)]
    exact g i (by omega)

def code (jobs : Bits → List Query) : Encoding where
  left := Siren.period
  right := Station.code.right
  start w := base (duration (jobs w))
  data w := List.ofFn fun j : Fin (top (Siren.width (jobs w))-base (duration (jobs w))).toNat =>
    chain (duration (jobs w)) (jobs w) (base (duration (jobs w))+↑j.val)

theorem installed (jobs : Bits → List Query) (w : Bits) :
    Restart.Matches ((code jobs).row w) (chain (duration (jobs w)) (jobs w))
      (Siren.width (jobs w)) := by
  intro i hi
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have e := west (jobs w) 0 i (by unfold base at h;omega)
    rw [Nat.zero_add] at e
    rw [aligned _ _ h,e]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show base (duration (jobs w))+↑(i-base (duration (jobs w))).toNat=i by omega]
  rename_i high
  simp only [List.length_ofFn] at high
  unfold top at high
  omega

theorem initial (jobs : Bits → List Query) (w : Bits) :
    State (duration (jobs w)) (jobs w) ((code jobs).row w) := state (installed jobs w)

theorem correct (jobs : Bits → List Query) (w : Bits) :
    detector.eventually ((code jobs).row w) ↔ ∃ a∈jobs w, a.reports :=
  detects (initial jobs w)

theorem later (jobs : Bits → List Query) (w : Bits) (t : Nat) (l : duration (jobs w)≤t) :
    ¬detector.fires (run ((code jobs).row w) t) ∧
      (Balance.detector.fires (run ((code jobs).row w) t) ↔ t%14=12) := by
  have a := finished (initial jobs w)
  have f := a.silent (t-duration (jobs w))
  have g := a.exact (t-duration (jobs w))
  rw [←run_add,Nat.add_sub_of_le l] at f g
  exact ⟨f,g⟩

theorem output {jobs : Bits → List Query} {w : Bits} {us rs : List Query} {q : Query}
    (atQ : jobs w=us++q::rs) :
    (∃ t, t<period q rs ∧ detector.fires (run ((code jobs).row w) (elapsed us (q::rs)+t))) ↔
      q.reports := by
  have h := initial jobs w
  rw [atQ] at h
  exact window h

theorem exactOutput {jobs : Bits → List Query} {w : Bits} {us rs : List Query} {q : Query}
    (atQ : jobs w=us++q::rs) (h : q.threshold≤q.word.count true+1)
    (t : Nat) (l : t<period q rs) :
    detector.fires (run ((code jobs).row w) (elapsed us (q::rs)+t)) ↔
      q.reports ∧ t+170=time q.threshold q.word.length := by
  have a := initial jobs w
  rw [atQ] at a
  exact reading a h _ l

end Rule30.HiddenTile.Sweep
