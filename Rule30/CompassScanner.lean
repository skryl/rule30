import Rule30.CompassRenew

/-!
The entire right side keeps evolving. The circuit reads three
of its current cells in each cycle and carries the output into
a second gate. The controller repeats at fixed physical sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Motion (Tape Left)
open FiniteDriver (Machine)

def skipArm := (MotionDriver.load Sensor.pad.tail).comp
  ((MotionDriver.emit Sensor.readout).comp ((Fork.compile Fork.script).comp Driver.busCode))

theorem skip_ok (w : Tape) : skipArm.run w=fun i => arm w (i+1) := by
  rw [skipArm,Machine.combine,MotionDriver.load_ok,Machine.combine,MotionDriver.emit_ok,
    Machine.combine,Fork.compile_ok,Driver.bus_ok]
  rfl

def senseCode :=
  (Machine.delay tile 658).comp ((Driver.rewind near far 953).comp skipArm)

theorem code_ok (w : Tape) : senseCode.run w=sample w := by
  have r := Driver.realize (leads w) (fun i => arm w (i+1)) 953 (fun i => by rw [leads])
  rw [show leads w 1=near by rw [leads],show leads w 0=far by rw [leads]] at r
  rw [senseCode,Machine.combine,Machine.combine,skip_ok,r]
  funext i
  rw [Machine.delay_ok,sample]

def controller := senseCode.comp (Driver.nandCode false)
def wire := controller.source

theorem wire_eq : sample (contact false wire)=wire := by
  rw [← Driver.nand_ok,← code_ok,← Machine.combine]
  exact Machine.fixed _ (((Machine.delay_pos _ (by decide : 0<658)).comp _).comp _)

def Live (x : Row) := Ready 1 wire x

def epoch (x : Row) (n : Nat) := run x (2634*n)
def output (x : Row) (n : Nat) := signal (epoch x n)

variable {x : Row} {n : Nat}

theorem Live.state (h : Live x) (n : Nat) : Live (epoch x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [epoch,Nat.mul_succ,run_add]
    apply together
    rw [wire_eq]
    exact ih

theorem Live.tape (h : Live x) :
    Ready 1 (sample (contact false wire)) x := by
  rw [wire_eq]
  exact h

theorem Live.measure (h : Live x) (n : Nat) :
    let t := 2634*n+950
    let a := run x t 297
    let b := run x t 298
    let c := run x t 299
    run x (t+2) 295=true ∧ run x (t+2) 296=false ∧
    run x (t+2) 297=(a && (b || c)) ∧ run x (t+3) 296=test a b c := by
  obtain ⟨_,_,_,_,_,_,_,_,r,s,u,_,v⟩ := cascade (h.state n).tape
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc,run_add _ (2634*n),run_add _ (2634*n),run_add _ (2634*n)]
  unfold signal test at u
  rw [Bool.not_not] at u
  exact ⟨r,s,u,v⟩

theorem Live.arrival (h : Live x) (n : Nat) :
    Left (run x (2634*n+953)) 295 (arm (contact false wire)) ∧
    run x (2634*n+953) 296=output x n := by
  rw [run_add]
  exact receive (h.state n).tape

theorem Live.count (h : Live x) (n : Nat) :
    Ready (output x n).toNat (contact false wire)
      (shift (run x (2634*n+1791)) 147) := by
  rw [run_add]
  exact write (h.state n).tape

theorem Live.gates (h : Live x) (n : Nat) :
    let t := 2634*n
    let b := run x (t+953) 296
    run x (t+1791) 150=(!b) ∧
    run x (t+1795) 148=false ∧ run x (t+1795) 149=true ∧
    run x (t+1795) 150=(!b) ∧ run x (t+1796) 149=true := by
  have a := (h.arrival n).2
  have r := (h.count n).gate
  obtain ⟨_,e,s,u,v,z⟩ := r
  rw [shift] at e
  rw [displaced,← run_add] at s u v z
  dsimp only
  rw [a]
  have b : decide ((output x n).toNat=0)=(!output x n) := by
    cases output x n <;> decide
  rw [b] at e v
  exact ⟨e,s,u,v,z⟩

theorem Live.test (h : Live x) (n : Nat) (b : Bool) :
    let y := applyBit (run x (2634*n+953)) 296 b
    Ready b.toNat (contact false wire) (shift (run y 838) 147) ∧
    Live (run y 1681) := by
  have r := boot_test (j:=296) (h.arrival n).1 b
  refine ⟨r,?_⟩
  dsimp only
  rw [show 1681=838+843 by decide,run_add _ 838 843]
  exact launch r

def seed (y : Tape) : Row := fun j =>
  if j<202 then Schedule.place wire 1 j else y (j-202).toNat

theorem prepared (y : Tape) : Live (seed y) := by
  have r := Schedule.ready wire 1
  refine ⟨⟨fun j lo hi => ?_,?_,?_⟩,fun i => ?_⟩
  · change j<197 at hi
    rw [seed,if_pos (by omega),r.1.1 _ lo hi]
  · intro i hi
    change i<5 at hi
    change seed y (197+i)=(17:Nat).testBit i
    rw [seed,if_pos (by omega)]
    exact r.1.2.1 _ hi
  · exact ⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  rw [seed,if_pos (by omega)]
  exact r.2 i

theorem exterior :
    ∃ (a b : Nat), 0<b ∧ ∀ y, ∀ j : Int, j< -↑a → seed y (j-b)=seed y j := by
  obtain ⟨a,b,hb,_,rep⟩ := controller.periodic
  refine ⟨a,b,hb,fun y j lo => ?_⟩
  have p := (prepared y).2
  have r := p (-1-j+b).toNat
  have u := p (-1-j).toNat
  rw [show (-1:Int)-↑(-1-j+b).toNat=j-b by omega,
      show (-1-j+b).toNat=(-1-j).toNat+b by omega] at r
  rw [show (-1:Int)-↑(-1-j).toNat=j by omega] at u
  rw [r,u]
  exact rep _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
