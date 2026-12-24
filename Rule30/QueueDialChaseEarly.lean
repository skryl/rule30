import Rule30.QueueDialChaseTicks

/-! Restricting the strip test to a fixed number of cells immediately
east of the previous contact leads to arbitrarily many premature
matches. In this range the local trace is still purely periodic. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

theorem buried (j : Nat) (l : Bearing.level p w≤j) :
    (unitClock p w).tap j + ↑j < ↑(Bearing.level p w) := by
  induction j with
  | zero => have := Gauge.negative p w 0 l;omega
  | succ j ih =>
    by_cases e : Bearing.level p w≤j
    · have := ih e
      have := (unitClock p w).decrease j
      omega
    have := Gauge.negative p w (j+1) l
    omega

theorem clipped (j s width k : Nat) (g : 2^(j+1) ∣ s)
    (l : (unitClock p w).tap j + ↑width + 286*↑k<0) :
    let q := unitClock p w
    Cursor.agrees (q.tap j+↑width) (q.tap j) (frame (q.row s) (143*k)) q.x := by
  intro q a e u
  have r : frame (q.row s) (143*k) a=frame Gauge.rail (143*k) a := by
    apply Pulse.cone
    intro i v y
    obtain ⟨d,rfl⟩ := g
    have t : q.tap (j+1)<i := Int.lt_of_lt_of_le (q.decrease j) (Int.le_trans e v)
    have z := q.periodic 0 (j+1) d i t
    rw [Nat.zero_add,q.zero] at z
    change q.tap j + ↑width + 286*↑k<0 at l
    rw [z,Gauge.fixed p w _ (by omega)]
  change q.tap j + ↑width + 286*↑k<0 at l
  rw [r,Skate.after,Gauge.fixed p w _ (by omega),Gauge.rail]
  apply Flare.same;omega

def early (n i width k : Nat) :=
  let q := unitClock p w
  let a := ray (base p w n) i
  let x := frame ((Bearing.code p).row w) (1+Gauge.age p w (n+1))
  Cursor.agrees (a+↑width) a (frame x (143*k)) q.x ∧
    ¬Cursor.agrees q.d a (frame x (143*k)) q.x

theorem premature (n i width k : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (t : contact p w n i) (z : 0<k) (u : width+286*k≤3*n) :
    early p w n i width k := by
  let q := unitClock p w
  let j := rank (Gauge.rank p w n) b
  let s := Gauge.age p w (n+1)
  have r : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
  have l : Bearing.level p w+3*n≤j := by unfold j rank Gauge.rank;split <;> omega
  have a := buried p w j (by omega)
  have g : 2^(j+1) ∣ s := by
    unfold s Gauge.age Gong.release
    rw [r]
    exact Nat.dvd_trans (divides _ _) (Nat.dvd_mul_right _ _)
  dsimp only [early]
  rw [lock p w n i b v e t,←Gauge.physical,Gauge.member]
  constructor
  · exact clipped p w j s width k g (by omega)
  have f : Cursor.first q.d (q.tap j) (q.row s) q.x (2^(j+1)) := by
    rw [Cursor.template q rfl]
    exact ⟨Nat.two_pow_pos _,Nat.le_refl _,Nat.dvd_add g (Nat.dvd_refl _)⟩
  have := Nat.lt_two_pow_self (n:=j+1)
  exact f.2.2 (143*k) (by omega) (by omega)

/-- A run that never empties furnishes arbitrarily many early echoes
in a single command, simultaneously for all offsets up to width. -/
theorem misleading (g : ¬empty p w) (width m : Nat) :
    ∃n i,contact p w n i ∧ flow p w (n+1)≠[] ∧
      ∀k,0<k → k≤m → early p w n i width k := by
  let n := width+286*m
  have live (r : Nat) : flow p w r≠[] := fun f => g ((exhausted ..).mpr ⟨r,f⟩)
  obtain ⟨b,v,e⟩ : ∃b v,flow p w n=b::v := by
    cases f : flow p w n with
    | nil => exact False.elim (live n f)
    | cons b v => exact ⟨b,v,rfl⟩
  obtain ⟨i,t⟩ := found p w n b v e
  exact ⟨n,i,t,live _,fun k z l => premature p w n i width k b v e t z (by unfold n;omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
