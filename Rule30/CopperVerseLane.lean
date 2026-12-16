import Rule30.CopperVerseTape

/-! A genuine control projection. The selected one-hot digit tests whether the first unmatched record became a held Y or a held X during the initial seek action. -/
namespace Rule30.Copper.Verse
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def A := Track.Latch.enlarge alphabet
def held (v : Bool) : Letter :=
  if v then .held .seek (.reg (some .Y)) else .held .seek (.reg (some .X))
def atY := A.place (.shadow (held true))
def index (a : Nat) := (Track.Latch.view alphabet .even (stem a)).length+atY

theorem align (v z : Bool) :
    Lane.even.stride A.B ∣ (Track.Mirror.block (.cell z (picked v))).length := by
  rw [Track.Mirror.block,Track.Alphabet.block_length]
  have d : Track.width controller A.B (.cell z (picked v))=16*A.B := by
    cases v <;> rfl
  exact Nat.dvd_add (Track.Latch.bank_dvd alphabet controller _) (d.symm ▸ Lane.even.divides)

theorem alignStem (a : Nat) : Lane.even.stride A.B ∣ (stem a).length := by
  have aux (n : Nat) : Lane.even.stride A.B ∣ ((List.replicate n X).flatMap packet).length := by
    induction n with
    | zero => exact Nat.dvd_zero _
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,List.length_append]
      exact Nat.dvd_add (align false false) ih
  rw [stem,lead,List.length_append,List.length_append]
  exact Nat.dvd_add (Nat.dvd_add (Track.Latch.panel_dvd alphabet controller .even [])
    (align false true)) (aux _)

theorem shadow (v : Bool) :
    ∃t, Track.Latch.view alphabet .even (packet (picked v))=
      Track.frame [true] (A.place (.shadow (held v))) (16*A.B)++t := by
  have d : Track.ok controller .even (.cell false (picked v))=true := by cases v <;> rfl
  have e : ∃t, Track.expand controller (A.extra controller) .even (.cell false (picked v))=
      .shadow (held v)::t := by cases v <;> exact ⟨_,rfl⟩
  obtain ⟨t,h⟩ := e
  rw [packet,Track.Mirror.block,Track.Latch.block_same alphabet controller d]
  change ∃t, Track.pick (Lane.even.stride A.B) (Lane.even.offset A.B) (A.block controller (A.program controller) _)=_
  rw [Track.Alphabet.filled A controller d rfl,h,Track.Alphabet.tape_cons]
  exact ⟨_,rfl⟩

theorem bit (i j n : Nat) (p : i≤n) :
    (Track.frame [true] j n)[i]?=some (decide (i=j)) := by
  rw [Track.frame,List.append_assoc]
  by_cases h : i<j
  · rw [List.getElem?_append_left (by rwa [Track.Z_length]),Track.Z,List.getElem?_replicate,
      if_pos h,decide_eq_false (by omega)]
  rw [List.getElem?_append_right (by rw [Track.Z_length];omega),Track.Z_length]
  by_cases g : i=j
  · subst i;rw [Nat.sub_self];simp
  rw [List.getElem?_append_right (by simp;omega),List.length_singleton,Track.Z,
    List.getElem?_replicate,if_pos (by omega),decide_eq_false g]

theorem inspect (v : Bool) :
    (Track.Latch.view alphabet .even (packet (picked v)))[atY]?=some v := by
  obtain ⟨t,e⟩ := shadow v
  have y : atY≤16*A.B := by have d := A.inside (.shadow (held true));unfold atY;omega
  have d := bit atY (A.place (.shadow (held v))) _ y
  rw [e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp d).choose,d]
  have g : atY≠A.place (.shadow (held false)) := by
    intro h
    have e := A.injective _ _ h
    have f : Sym.shadow (held true)≠Sym.shadow (held false) := by decide
    exact f e
  cases v
  · rw [decide_eq_false g]
  rw [decide_eq_true (show atY=A.place (.shadow (held true)) from rfl)]

theorem projected {a b : Nat} (h : a<b) (v : Bool) :
    (Track.Latch.view alphabet .even (word a b v))[index a]?=some v := by
  obtain ⟨t,w⟩ := decomposition h v
  have d := inspect v
  rw [w,Track.Latch.view_append alphabet _ _ (alignStem _),
    Track.Latch.view_append alphabet (packet (picked v)) t (align v false),index,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp d).choose,d]

end Rule30.Copper.Verse
