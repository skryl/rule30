import Rule30.TrackPairReadNineBeatResult

/-! A single contiguous query on the row at the supplied tick.
The tested word length can be held fixed for all repeats of one label. -/
namespace Rule30.TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass hiding ray
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (ticket ticketLe plan valid wins date epoch edge period spacious
  ray depth duration within request offer phase)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2100000

def base (p : CTS.Program) (e : Nat) := ticket (panel p) e
def blank (p : CTS.Program) (w : Word) (e : Nat) :=
  ∀j,ray (base p e)≤j → j< -2 → frame ((Queue.code p).row w) (date p e) j=false

variable {p : CTS.Program} {w : Word} {e t : Nat}

theorem selfBase (a : valid p e) : base p (base p e)=base p e := by
  have h : base p e=Serial.base (panel p) (Serial.label (panel p) (base p e)) := a.1
  rw [h]
  exact TrackFlag.Walk.retained ..

theorem baseValid (a : valid p e) : valid p (base p e) ∧ plan p (base p e)=plan p e := by
  have g : ticket (panel p) (base p e)=ticket (panel p) e := selfBase a
  simp only [valid,plan,g]
  exact ⟨a,True.intro⟩

theorem matchWord (a : valid p e) : blank p w e ↔ wins p w e := by
  constructor
  · intro h
    have z := TrackFlag.Walk.marker p w e
    have y : ray e+2*↑(duration e)=(panel p).source := by
      have : (panel p).source=(-2:Int) := rfl
      unfold ray depth
      omega
    rw [y,TrackFlag.Walk.snapshot] at z
    apply TrackFlag.Walk.exact a
    apply ((panel p).reset _ _).mp
    apply ((panel p).blank _ _).mpr
    refine ⟨z,?_⟩
    intro i l u
    obtain ⟨v,k⟩ := baseValid a
    have b := TrackFlag.Walk.far v
    rw [k] at b
    rw [←TrackFlag.Walk.snapshot]
    exact h i (by omega) u
  intro h i l u
  have b : base p e≤e := ticketLe _ _
  exact TrackFlag.Walk.empty a h i (by unfold ray depth duration at *;omega) u

def word (x : Row) (left : Int) (n : Nat) : List Bool :=
  (List.range n).map (fun i : Nat => x (left+i))

theorem zeros (x : Row) (left : Int) (n : Nat) :
    ((word x left n).all (fun b => !b))=true ↔
    ∀j,left≤j → j<left+n → x j=false := by
  simp only [word,List.all_eq_true,List.mem_map,List.mem_range,Bool.not_eq_true']
  constructor
  · intro h j l u
    exact h _ ⟨(j-left).toNat,by omega,by rw [show left+↑(j-left).toNat=j by omega]⟩
  rintro h _ ⟨j,l,rfl⟩
  exact h _ (by omega) (by omega)

theorem physical (p : CTS.Program) (w : Word) (e : Nat) :
    let t := date p e
    let b := base p e
    let x := run ((Queue.code p).row w) t
    ((word x (↑t+ray b) (depth b)).all (fun v => !v))=true ↔ blank p w e := by
  simp only [zeros,blank,frame]
  constructor
  · intro h j l u
    exact h _ (by omega) (by unfold ray;omega)
  intro h j l k
  simpa only [Int.sub_add_cancel] using h (j-↑(date p e)) (by omega) (by unfold ray at k;omega)

end Rule30.TrackPairRead.Snapshot
