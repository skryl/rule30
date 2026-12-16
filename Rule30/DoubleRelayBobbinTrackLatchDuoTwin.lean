import Rule30.DoubleRelayBobbinTrackLatchDuoTwinPlan
import Rule30.DoubleRelayBobbinTrackLatchDuoTwinCycle
import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! Two retryable fourteen-command contacts on one initial board.
Every successful pair of contacts admits a single generated edit
that delays the first site-two break by exactly 22 ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Shutter (Verdict)
set_option Elab.async false

variable {P v : Word} {H : Prop} (h : Emitter P v H)
    (s : ¬H → Edge.Last P v) (i j : Nat)
local notation "X" => board P v i j
local notation "A" => approach P v j
local notation "T" => time P v j
local notation "U" => pair P v i
local notation "V" => pair P v j

/-- The last date is relative to the row at which we intervene.
In the initial clock this second break would occur at T+2A+36. -/
def Double (P v : Word) (i j : Nat) :=
  let x := board P v i j
  let t := time P v j
  let a := approach P v j
  run x (t+2) (a+8)=false ∧
  Column.Heartbeat.breaks x (t+2*a.toNat+14) ∧
  Column.Heartbeat.breaks (Quiet.Beam.veto x (t+2) (a+8)) (2*a.toNat+34)

include h

theorem exteriors :
    (∀k<13,X k=bit (38+k)) ∧
    (∀k>move P v j+↑(TrackOrigin.tag (program P) (tape v)).length+1,X k=false) := by
  have q := (aligned P v j).exterior (contact i j h) (Nat.zero_le _)
  constructor
  · intro k l
    rw [show X k=bit (51+39*↑(0:Nat)+(k-13)) from q k l]
    exact same (by omega)
  intro k l
  have a := literal P v i j (k-move P v j) (by omega)
  rw [Int.sub_add_cancel,East.row,TrackOrigin.literalRow] at a
  exact a.trans (TrackOrigin.tail _ _ _ (by omega))

theorem registered (l : i+14<j) :
    run X T (A+8)=(!former P v j X i) ∧ run X T (A+9)=former P v j X (i+14) ∧
    run X T (A+12)=former P v j X j ∧ run X T (A+13)=former P v j X (j+14) := by
  rw [preserved _ _ _ _ _ (by omega),preserved _ _ _ _ _ (by omega),
    preserved _ _ _ _ _ (by omega),preserved _ _ _ _ _ (by omega)]
  exact (contact i j h).pins

theorem contacts :
    run X (T+2) (A+8)=(!U) ∧ run X (T+16) A=U ∧ run X (T+38) A=(U || V) := by
  have g := contact i j h
  rw [run_add,run_add,run_add]
  exact ⟨g.nand,g.unedited⟩

theorem supplied :
    Verdict X (date T A U) (U || V) ∧
    Verdict (trial (run X T) A true) (2*(A).toNat+34) V :=
  ⟨verdict (aligned P v j) (contact i j h),inhibited (aligned P v j) (contact i j h)⟩

theorem double_iff :
    Double P v i j ↔ U=true ∧ V=true := by
  simp only [Double]
  have r (e : U=true) :
      Column.Heartbeat.breaks X (T+2*(A).toNat+14) ∧
      (Column.Heartbeat.breaks (Quiet.Beam.veto X (T+2) (A+8)) (2*(A).toNat+34) ↔ V=true) := by
    obtain ⟨_,a,b⟩ := intervention (aligned P v j) (contact i j h) e
    refine ⟨(a.2.2.1 _).mpr ⟨rfl,rfl⟩,?_⟩
    rw [b.2.2.1,and_iff_left rfl]
    rfl
  rw [(contacts h i j).1,show ((!U)=false)=(U=true) by cases U <;> decide]
  exact ⟨fun ⟨e,_,v⟩ => ⟨e,(r e).2.mp v⟩,
    fun ⟨e,v⟩ => ⟨e,(r e).1,(r e).2.mpr v⟩⟩

include s

theorem quiet (no : ¬H) :
    Column.Heartbeat.intact X ∧ Column.Heartbeat.intact (trial (run X T) A true) := by
  have f (k : Nat) : pair P v k=false :=
    Bool.eq_false_iff.mpr (fun e => no (hit h s e))
  obtain ⟨a,b⟩ := supplied h i j
  rw [a.2.1,b.2.1,f,f]
  exact ⟨rfl,rfl⟩

/-- Both tests succeed even after skipping any number of complete latch returns. -/
theorem recurring (cut : Nat) :
    (∃k,cut≤k ∧ ∀n m,Double P v (k+88*n) (k+88*n+88*(m+1))) ↔ H := by
  constructor
  · rintro ⟨k,_,g⟩
    exact hit h s (((double_iff h _ _).mp (g 0 0)).1)
  intro u
  obtain ⟨k,e,r⟩ := (train h s cut).mpr u
  refine ⟨k,e,fun n m => (double_iff h _ _).mpr ⟨r n,?_⟩⟩
  rw [show k+88*n+88*(m+1)=k+88*(n+m+1) by omega]
  exact r _

omit h s
namespace Script
open Edge.Script (word correct last)
variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (z : Two.Config (Fin n))

theorem inspect (cut : Nat) :
    (∃k,cut≤k ∧ ∀n m,Double Edge.Script.P (word q z) (k+88*n) (k+88*n+88*(m+1))) ↔
      Halts (Two.step q) (Two.stopped q) z := recurring (correct q z) (last q z) cut

end Script
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
