import Rule30.CompassWrite

/-!
No command depends on any tape beyond the next block when
computing the current right word. This is a statement about all
those cells, including the contents beyond the marker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Motion (Tape)
open FiniteDriver (Machine)
open FastReturn (Agree)

variable {u v : Tape} {k : Nat}

theorem machine_same (m : Machine) (h : Agree u v k) :
    Agree (m.run u) (m.run v) k := by
  have aux (i : Nat) (le : i≤k) : m.history u i=m.history v i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Machine.history,Machine.history,ih (by omega),h i (by omega)]
  intro i hi
  rw [Machine.run,Machine.run,aux _ (by omega),h i hi]

theorem delays (m : Machine) (p : Tape) (n : Nat) (h : Agree u v k) :
    Agree (((Machine.delay p n).comp m).run u)
      (((Machine.delay p n).comp m).run v) (k+n) := by
  intro i hi
  rw [Machine.combine,Machine.combine,Machine.delay_ok,Machine.delay_ok]
  split
  · rfl
  exact machine_same m h _ (by omega)

private theorem fork (h : Agree u v k) (ops : List Fork.Op) :
    Agree (Fork.load u ops) (Fork.load v ops) (k+ops.length) := by
  induction ops with
  | nil => exact h
  | cons o ops ih =>
    rw [List.length_cons,←Nat.add_assoc]
    cases o with
    | tick a b => exact ih.code_of [(a,b)]
    | take b => exact ih.place_of [b]

theorem arm_same (h : Agree u v k) : Agree (arm u) (arm v) (k+987) := by
  have r : Agree (bus u) (bus v) (k+938) := by
    rw [← Driver.bus_ok,← Driver.bus_ok v,Driver.busCode]
    exact delays _ _ _ h
  exact ((fork r Fork.script).code_of Sensor.readout).place_of Sensor.pad

theorem reset_same (h : Agree u v k) :
    Agree (contact false u) (contact false v) (k+990) := by
  rw [← Driver.nand_ok,← Driver.nand_ok _ v,Driver.nandCode,Machine.combine,Machine.combine,
      Machine.combine,Machine.combine,Driver.arm_ok,Driver.arm_ok]
  have p := arm_same h
  intro i hi
  rw [Machine.delay_ok,Machine.delay_ok]
  split
  · rfl
  exact machine_same _ p _ (by omega)

theorem stable (u v : Tape) :
    Agree (arm (contact false u)) (arm (contact false v)) 1977 :=
  arm_same (reset_same (k:=0) (fun _ h => False.elim (Nat.not_lt_zero _ h)))

theorem load_same (o : Command) (h : Agree u v k) :
    Agree (o.load u) (o.load v) (k+2634) := by
  rw [← Command.machine_ok,← Command.machine_ok _ v,Command.machine,Machine.combine,
      Machine.combine,Machine.combine,Machine.combine,Machine.combine,Machine.combine,
      Driver.arm_ok,Driver.arm_ok,Driver.nand_ok,Driver.nand_ok]
  intro i hi
  rw [Machine.delay_ok,Machine.delay_ok]
  split
  · rfl
  exact machine_same _ (arm_same (reset_same h)) _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
