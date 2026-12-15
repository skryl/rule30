import Rule30.HiddenTileSirenChain

/-! A single literal western period, independent of the input
lengths, thresholds and continuation. The terminal phase is the
total elapsed time, so all initial rows start in phase zero. -/
namespace Rule30.HiddenTile.Siren
open Curtain (Query top time model plant port clockPair)
open Restart (Bits gap edge)
open Curtain

theorem positive (rs : List Query) : 0≤top (width rs) := by
  cases rs <;> rw [width] <;> unfold top <;> first | decide | unfold size;omega

theorem west (rs : List Query) (t : Nat) :
    Before (chain (t+duration rs) rs) (-66*↑(duration rs)) t := by
  induction rs generalizing t with
  | nil =>
    intro i hi
    rw [chain,endRow,if_pos (by rw [duration] at hi;omega),duration]
    rfl
  | cons a rs ih =>
    let r := time a.threshold a.word.length
    let m := width rs
    let y := chain (t+r+gap m+duration rs) rs
    have u : Before y (-66*↑(duration rs)) (t+r+gap m) := ih _
    have l : 0≤top m := positive rs
    have f := rewindBefore (j:=top m) (Restart.pause m) (by omega) (by omega) u
    have z : Before (model m y) (-66*↑(duration rs)-66*↑(gap m)) (t+r) := by
      intro i hi
      rw [model,if_pos (by unfold edge;unfold top at l;omega)]
      exact f i hi
    have g := rewindBefore (j:=0) clockPair (by omega) (by omega) z
    rw [duration,show time a.threshold a.word.length=r by rfl,show width rs=m by rfl,
      show t+(r+gap m+duration rs)=t+r+gap m+duration rs by omega]
    intro i hi
    rw [chain,plant,if_pos (by unfold port;unfold r at hi;omega)]
    exact g i (by omega)

def base (d : Nat) : Int := (-66*↑d/728)*728

def period : Period where
  bits := List.ofFn fun j : Fin 728 => field 0 (-1-↑j.val)
  positive := by rw [List.length_ofFn];decide

theorem aligned (d : Nat) (i : Int) (l : i<base d) :
    period.read (base d-i-1).toNat=field 0 i := by
  simp only [period,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  apply cell_eq rfl
  unfold index base at *
  split <;> split <;> omega

def code (jobs : Bits → List Query) : Encoding where
  left := period
  right := Station.code.right
  start w := base (duration (jobs w))
  data w := List.ofFn fun j : Fin (top (width (jobs w))-base (duration (jobs w))).toNat =>
    chain (duration (jobs w)) (jobs w) (base (duration (jobs w))+↑j.val)

theorem installed (jobs : Bits → List Query) (w : Bits) :
    Restart.Matches ((code jobs).row w) (chain (duration (jobs w)) (jobs w)) (width (jobs w)) := by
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

end Rule30.HiddenTile.Siren
