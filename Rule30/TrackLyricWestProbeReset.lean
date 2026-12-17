import Rule30.TrackLyricWestProbeFabric

/-! A reset wave at maximum speed. At the first hit each site
ignores both its old state and its eastern neighbor. One tick later
it still ignores that neighbor. This protects the entire new
forward cone, even when earlier reset flags survive outside it. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

structure Site where
  hot : Bool
  body : History Cell
abbrev Line := Nat → Site

def sweep (base : Bool) (x : Packet) (l c r : Site) : Site :=
  let hit := !base && l.hot
  let center := if hit then empty else c.body
  let east := if hit || c.hot then empty else r.body
  ⟨hit,step base x l.body center east⟩

theorem interior (x : Packet) (l c r : Site) :
    sweep false x l c r=sweep false none l c r := rfl

def load (d : Line) : Line
  | 0 => ⟨true,start⟩
  | j+1 => d (j+1)
def march (x : Packet) (d : Line) : Line :=
  fun j => sweep (decide (j=0)) x (d (j-1)) (d j) (d (j+1))
def cycle (d : Line) (f : Nat → Pair) (D : Nat) : Nat → Line
  | 0 => load d
  | t+1 => march (source f D (t+1)) (cycle d f D t)

variable {j t : Nat} (d : Line) (f : Nat → Pair) (D : Nat)

theorem hitTime :
    (!decide (j=0) && decide (t=j-1))=decide (t+1=j) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : j=0 <;> simp [h] <;> omega

theorem clean (l : j≤t) :
    cycle d f D t j=⟨decide (t=j),stack f D t j⟩ := by
  induction t generalizing j with
  | zero =>
    obtain rfl : j=0 := by omega
    rw [beginning];rfl
  | succ t ih =>
    rw [cycle,march,sweep,ih (j:=j-1) (by omega)]
    dsimp only
    rw [hitTime]
    by_cases h : t+1=j
    · rw [decide_eq_true h,Bool.true_or,if_pos rfl,if_pos rfl,←update,
        untouched _ _ _ j (by omega),untouched _ _ _ (j+1) (by omega)]
    rw [ih (j:=j) (by omega)]
    dsimp only
    rw [decide_eq_false h,Bool.false_or,if_neg (by decide)]
    by_cases a : t=j
    · rw [decide_eq_true a,if_pos rfl,←update,untouched _ _ _ (j+1) (by omega)]
    rw [decide_eq_false a,if_neg (by decide),ih (j:=j+1) (by omega)]
    dsimp only
    rw [update]

theorem boundary (t : Nat) : (cycle d f D t 0).body=stack f D t 0 := by
  rw [clean _ _ _ (Nat.zero_le _)]

theorem observe (t : Nat) : flash (cycle d f D t 0).body=test f D t := by
  rw [boundary,reportCell]

theorem restart (e : Line) (l : j≤t) :
    cycle d f D t j=cycle e f D t j := by
  rw [clean _ _ _ l,clean _ _ _ l]

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid
