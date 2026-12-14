import Rule30.WatchHeadEmitterWrite

/-!
The active literal changes the locations and contents of the
register. A band comparison on those actual rays has the same
logical period as a comparison at the corresponding address of
the reference layout. No reference trajectory is an observer input.
-/
namespace Rule30.HeadEmitter
open HeadRom (Deck)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (someUpTo anyBound)

def row (c : Bool) (d : Deck) (j : Nat) (w : Word) := live c d (HeadRom.launch j w)
def after (x : Row) (t : Nat) := Ruler.frame x (32*t)

theorem tick (c : Bool) (d : Deck) (s u : Nat) :
    (q c).after (live c d s) u=live c d (s+u) := advance c d s u

theorem clear (c : Bool) (d : Deck) (s j : Nat) :
    (q c).clear j (live c d s)=true ↔ 2^j ∣ s := by
  rw [←(q c).reset,Rotor.Front.Pair.Compass.Queue.Panel.clear,
    Rotor.Front.Pair.Compass.Queue.Panel.clear,(q c).band,(q c).band]
  constructor <;> intro h i lo hi
  · rw [←reference c d s i hi];exact h _ lo hi
  rw [reference _ _ _ _ hi];exact h _ lo hi

theorem same (c : Bool) (d : Deck) (s u k : Nat) :
    (q c).matchesAt (live c d s) (live c d u) k=
      (q c).matchesAt ((q c).stream s) ((q c).stream u) k := by
  rw [Bool.eq_iff_iff,(q c).band,(q c).band]
  constructor <;> intro h i lo hi
  · rw [←reference c d s i hi,←reference c d u i hi];exact h _ lo hi
  rw [reference _ _ _ _ hi,reference _ _ _ _ hi];exact h _ lo hi

theorem aligned (c : Bool) (d : Deck) (s j : Nat) :
    (q c).clear j (live c d s)=HeadPilot.q.clear j (HeadRom.live d s) := by
  rw [Bool.eq_iff_iff,clear,HeadRom.clear]

theorem hits (c : Bool) (d : Deck) (s j : Nat) :
    ((q c).clear j (live c d s) && live c d s ((q c).tap j))=
      (HeadPilot.q.clear j (HeadRom.live d s) && HeadRom.live d s (HeadPilot.q.tap j)) := by
  have h : (q c).tap j≤(q c).source := by have := (q c).geometry j;omega
  have k : HeadPilot.q.tap j≤HeadPilot.q.source := by have := HeadPilot.q.geometry j;omega
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.and_eq_true,clear,HeadRom.clear,
    reference c d s _ h,HeadRom.stream d s _ k]
  by_cases z : 2^j ∣ s
  · obtain ⟨m,rfl⟩ := z
    rw [(q c).active,HeadPilot.q.active]
  simp [z]

theorem compare (c : Bool) (d : Deck) (s u k : Nat) :
    (q c).matchesAt (live c d (s+u)) (live c d s) k=
      HeadPilot.q.matchesAt (HeadRom.live d (s+u)) (HeadRom.live d s) k := by
  rw [Bool.eq_iff_iff,same,HeadRom.same,(q c).period,HeadPilot.q.period]

theorem firstClear (c : Bool) (d : Deck) (s j t : Nat) :
    (q c).firstAt (live c d s) ((q c).clear j) t=
      HeadPilot.q.firstAt (HeadRom.live d s) (HeadPilot.q.clear j) t := by
  simp only [Rotor.Front.Pair.Compass.Queue.Panel.firstAt,tick,HeadRom.tick,aligned]

theorem firstReturn (c : Bool) (d : Deck) (s j t : Nat) :
    (q c).firstAt (live c d s) (fun y => (q c).matchesAt y (live c d s) j) t=
      HeadPilot.q.firstAt (HeadRom.live d s)
        (fun y => HeadPilot.q.matchesAt y (HeadRom.live d s) j) t := by
  simp only [Rotor.Front.Pair.Compass.Queue.Panel.firstAt,tick,HeadRom.tick,compare]

theorem light (c : Bool) (d : Deck) (s : Nat) :
    live c d s 12=HeadRom.live d s 12 :=
  upper _ _ _ _ (by decide)

theorem empty (c : Bool) (d : Deck) (j : Nat) (w : Word) :
    row c d j w 12=w.isEmpty := (light ..).trans (HeadRom.empty d j w)

theorem survives (c : Bool) (d : Deck) (j : Nat) (w v : Word) (h : w≠[]) :
    (q c).matchesAt (row c d j (w++v)) (row c d j w) (5*HeadRom.slot j w+2)=true := by
  have e := HeadRom.saved d j v h
  rw [HeadRom.row,HeadRom.row,←HeadRom.appended] at e
  rw [row,row,←HeadRom.appended,compare]
  exact e

theorem kept (c : Bool) (d : Deck) (j : Nat) (w v : Word) (i : Nat) (h : i<w.length) :
    let u := (q c).tap (5*(j+i)+1)
    row c d j (w++v) u=row c d j w u := by
  have e : w≠[] := by intro z;rw [z,List.length_nil] at h;omega
  have a := (q c).geometry (5*(j+i)+1)
  exact ((q c).band ..).mp (survives c d j w v e) _
    ((q c).decreasing (by unfold HeadRom.slot;omega)) (by omega)

end Rule30.HeadEmitter
