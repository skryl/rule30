import Rule30.HiddenTileOakInstall

/-! A fixed pair of exterior words, one period-101 terminal,
and a single observation site for all autonomous delays. -/
namespace Rule30.HiddenTile.Oak
open Ash (period)

def clock := encode (fun w => once w.length) List.length (fun _ => false)
def signal (w : List Bool) := clock.row w

theorem clocked (w : List Bool) : signal w=launchRow (once w.length) w.length false :=
  loadedRow _ _ _ _

theorem established (w : List Bool) :
    Loaded (once w.length) w.length 0 (signal w) ∧ signal w 0=false := by
  rw [clocked]
  exact installedRow ..

theorem release (w : List Bool) (i : Nat) (l : i≤w.length) :
    Spruce.Window (tape (signal w) i) (decide (i=w.length)) ∧
    (marked (signal w) i ↔ i=w.length) := by
  obtain ⟨g,e⟩ := established w
  have h := g.window l
  rw [e,state_once,Bool.false_xor,
    show decide (w.length<i+1)=decide (i=w.length) from decide_eq_decide.mpr (by omega)] at h
  exact ⟨h,((Cedar.transcript h 0).2.2.2.2.2).trans (by simp)⟩

theorem timed (w : List Bool) (t : Nat) :
    found (run (signal w)) t ↔ t=period*w.length+13012 := by
  rw [(established w).1.found]
  constructor
  · rintro ⟨k,l,e,u⟩
    rw [(release w k l).2] at u
    rw [e,u,anchor]
  exact fun e => ⟨w.length,by omega,by rw [e,anchor],(release w _ (by omega)).2.mpr rfl⟩

theorem silence (w : List Bool) {d j : Nat} (c : Strike d j) (t : Nat) :
    ¬found (edit (signal w) w.length d j) t := by
  obtain ⟨g,e⟩ := established w
  have h := g.veto (by omega : w.length≤w.length) ((release w _ (by omega)).2.mpr rfl) c
  rw [h.decode]
  simp only [e,cold]
  simp

theorem held (w : List Bool) (i : Nat) (l : i<w.length) :
    let x := signal w
    let y := gate x (i+1)
    let v := Cedar.result (tape x i)
    ¬marked x i ∧ v=false ∧ y 0=v ∧
    (∀b,Spruce.reader.parse (tape x (i+1)) 0 [b]=true ↔ b=Maple.select y 0 v) ∧
    Maple.select y 0 v=decide (i+1=w.length) ∧
    Maple.select y 0 (!v)=(!decide (i+1=w.length)) := by
  obtain ⟨g,e⟩ := established w
  have r := release w i (by omega)
  have a := release w (i+1) l
  obtain ⟨p,h⟩ := g.live l
  have q := (menu p.prefix).cells
  have v : Cedar.result (tape (signal w) i)=false := by
    rw [Cedar.result,r.1.lastBit,decide_eq_false (by omega)]
  have y : gate (signal w) (i+1) 0=false := by
    rw [h,e,state_once,Bool.false_xor,decide_eq_false (by omega)]
  dsimp only
  rw [r.2,v,y]
  refine ⟨by omega,rfl,rfl,?_,?_,?_⟩
  · intro b
    rw [Cedar.parsed a.1,Maple.select,q.1]
    rfl
  · rw [Maple.select,q.1]
    rfl
  rw [Maple.select,q.2.1]
  simp [once,toggle]

theorem sized (w : List Bool) : (clock.data w).length≤99671+1071028*w.length := cost _ _ _ _

end Rule30.HiddenTile.Oak
