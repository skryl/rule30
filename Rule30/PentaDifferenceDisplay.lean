import Rule30.PentaDifferenceFinite

/-! The 24 control commands are raw disjoint sites. Each complete
18-digit write is present by tick 120 at one fixed site per station
and is also present simultaneously at tick 151. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Pace (roll)
set_option Elab.async false

def rawSites : List Nat :=
  [185,182,179,192,177,181,189,184,180,187,178,176,175,194,197,174,171,201,202,196,172,183,198,186]
def positions : List Nat := [35,38,29,41,18,43,23,37,32,36,31,30,27,34,39,42,26,15]
def dates : List Nat := [1,2,8,11,14,16,21,59,62,77,90,92,97,98,99,108,114,120]

theorem distinct : rawSites.Nodup ∧ positions.Nodup ∧ dates.Pairwise (· < ·) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem displays (p : Pair) :
    rawSites.map (patch p).testBit=control p ∧
    positions.map (roll (patch p) 151).testBit=packet p ∧
    dates.map (fun t => (roll (patch p) t).testBit (178-t))=packet p := by
  rcases p with ⟨_|_,_|_⟩ <;> decide +kernel

variable (s : Stream) (i : Nat)

theorem sample (t j : Nat) (l : j<492-2*t) :
    run (row s) t (gate i+↑t+↑j)=(roll (patch (s i)) t).testBit j := by
  rw [show gate i+↑t+↑j=gate i+↑j+↑t by omega]
  exact cone (plate s i) t j l

theorem inputs :
    Slant.read (row s) (gate i) rawSites=control (s i) := by
  rw [←(displays _).1]
  apply List.map_congr_left
  intro j h
  exact plate _ _ _ (by simp [rawSites] at h;omega)

theorem spatial :
    Slant.read (run (row s) 151) (gate i+151) positions=packet (s i) := by
  rw [←(displays _).2.1]
  apply List.map_congr_left
  intro j h
  exact sample _ _ 151 _ (by simp [positions] at h;omega)

theorem stationary :
    dates.map (fun t => run (row s) t (gate i+178))=packet (s i) := by
  rw [←(displays _).2.2]
  apply List.map_congr_left
  intro t h
  have a : t≤120 := by simp [dates] at h;omega
  rw [show gate i+178=gate i+↑t+↑(178-t) by omega]
  exact sample _ _ _ _ (by omega)

theorem sweepRead (s : Data) :
    (List.range s.length).flatMap (fun i =>
      Slant.read (run (board s) 151) (gate i+151) positions)=writes s := by
  simp only [board,spatial]
  have g : (List.range s.length).map (padded s)=s := by
    apply List.ext_getElem
    · simp
    intro i h l
    rw [List.getElem_map,List.getElem_range,nth s i l]
  rw [←List.flatMap_map,g]
  rfl

end Rule30.Penta.Slant.Difference
