import Rule30.TrackChimeRayOrbit

/-! The two-sample test is correct for every sufficiently late phase.
The commands and timers remain external. -/
namespace Rule30.TrackChime.Ray
open HiddenTile.Ivy.Fifo (Word line)
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 250000

variable (p : CTS.Program) (w : Word) (c : Choices) (x : Row)

def changeAt (i t : Nat) :=
  cell p w c x i (t+4*Cone.half p w i)≠cell p w c x i t

def alarm (i : Nat) := changeAt p w c x i (time p w c x i)

theorem terminal (i : Nat) :
    alarm p w c (Cone.row p w) i ↔ line p w i=[] := by
  rw [alarm,changeAt,literal _ _ _ _ _ (by omega),literal _ _ _ _ _ (by omega)]
  exact breakAt _ _ _ _

theorem valid (i t : Nat) (a : start p w c (Cone.row p w) i+5*Cone.half p w i≤t) :
    cell p w c (Cone.row p w) i t=raw p w i t := by
  rw [beginAt] at a
  have b := earlier p w i
  have z := (bounds p w i).2
  have g := Cone.large p w i
  simp only [cell,synced,voltage,scan,firstDate]
  have e : (reference p w c i).cursor=east (launchAt p w c i) (-1-↑(previous p w i)) := rfl
  rw [e,acquired (u:=delay p w i-previous p w i) (leading p w c i)
    (by omega) (by omega) (by omega),Nat.add_sub_of_le (by omega)]
  rfl

/-- Every sample in this range is taken on the actual trajectory. -/
theorem retries (i t : Nat)
    (a : start p w c (Cone.row p w) i+5*Cone.half p w i≤t)
    (b : t≤time p w c (Cone.row p w) i+6*Cone.half p w i) :
    t+4*Cone.half p w i<start p w c (Cone.row p w) (i+1) ∧
    (changeAt p w c (Cone.row p w) i t ↔ line p w i=[]) ∧
    decode (cell p w c (Cone.row p w) i t)
      (cell p w c (Cone.row p w) i (t+2*Cone.half p w i))
      (cell p w c (Cone.row p w) i (t+4*Cone.half p w i))=(line p w i).head? := by
  constructor
  · have g := Cone.before p w (Cone.row p w) c i (i+1) (by omega)
    rw [readAt,sampleAt] at b
    rw [beginAt,launchAt]
    unfold Cone.report at g
    omega
  rw [changeAt,valid _ _ _ _ _ (by omega),valid _ _ _ _ _ a,valid _ _ _ _ _ (by omega)]
  exact ⟨breakAt _ _ _ _,clear _ _ _ _⟩

theorem cofinal (service : Nat → Prop) (live : ∀n,∃i,n≤i ∧ service i) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ alarm p w c (Cone.row p w) i) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  apply Iff.trans _ (Penta.Observer.cofinal p p w service live (fun _ => 0) cut)
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
    (terminal p w c i).trans (Penta.Observer.actual ..).symm

theorem permanent :
    (∃i,∀j,i≤j → alarm p w c (Cone.row p w) j) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,d⟩
    exact ⟨i,(terminal p w c i).mp (d _ (Nat.le_refl i))⟩
  rintro ⟨i,a⟩
  refine ⟨i,fun j l => (terminal p w c j).mpr ?_⟩
  have v := Penta.Observer.stable p p w (n:=i) a l 0
  exact (Penta.Observer.actual ..).mp v

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def signal (i : Nat) := alarm Penta.Fixed.source (Penta.Fixed.input q s) c
  (Cone.row Penta.Fixed.source (Penta.Fixed.input q s)) i

theorem universal :
    (∃i,signal c q s i) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun i => terminal Penta.Fixed.source (Penta.Fixed.input q s) c i

theorem forever :
    (∃i,∀j,i≤j → signal c q s j) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (permanent Penta.Fixed.source (Penta.Fixed.input q s) c).trans (Penta.Fixed.correct q s)

theorem skipped (a b : Nat → Nat) (service : Nat → Prop)
    (live : ∀n,∃i,n≤i ∧ service i) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ signal (Short.trials a b) q s i) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (cofinal Penta.Fixed.source (Penta.Fixed.input q s) _ service live cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Ray
