import Rule30.DoubleTapeSensorEast

/-! Each continuing turn asks the same yes/no question of an
eight-bit physical observation. Every one of the 256 answers is
certified against the full cone, with arbitrary continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
open Ruler Routing.Op Two.Feedback.Five
open Rule30.Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false

def mask : Nat := 0x5453544354575646545354435457565654535443545756465457544354575457
def accept (v : Nat) := mask.testBit v
def byte (x : Row) := pack (fun i => x (9+i)) 8
def sample (x : Row) (n : Nat) := pack (fun i => run x (period*n+91617) (31+i)) 8
private def raw (b : Nat) := code ||| (259 ||| (b <<< 9)) <<< 63

private theorem table (b : Fin 256) : 1≤Quick.clear (raw b.val) 80 46 ∧
    (evolve (raw b.val) 46).testBit 0=accept b.val := by
  decide +revert +kernel

variable {x y : Row} {q : Bool}

theorem byte.small (x : Row) : byte x<256 := pack_lt _ _

theorem sample.physical (x : Row) (n : Nat) :
    sample x n=byte (probe (atTurn x n)) := by
  unfold byte sample
  apply congrArg (fun f => pack f 8)
  funext i
  rw [run_add,probe,shift,atTurn,show (9:Int)+i+22=31+i by omega]

theorem sense.byte (a : LeftEq x (sense y)) (f : Fits x 0 9 (portWord q)) :
    Guarded.after x 46 63 0=(q && accept (Sensor.byte x)) := by
  cases q with
  | false =>
    have p : x 0=false := (f 0 (by decide)).trans (by decide)
    have g : x 1=true := (f 1 (by decide)).trans (by decide)
    rw [(sense.act a g).2,p,Bool.false_and,Bool.false_and]
  | true =>
    have suffix : Fits x (0+↑(9:Nat)) 8 (Sensor.byte x) := by
      intro i hi
      rw [Sensor.byte,pack_bit,decide_eq_true hi,Bool.true_and]
      rfl
    have all : Fits x (-63) 80 (raw (Sensor.byte x)) :=
      input a (by decide) (by decide) low (f.join suffix (by decide))
    obtain ⟨l,g⟩ := table ⟨_,Sensor.byte.small x⟩
    rw [Bool.true_and]
    exact (Quick.reveal all 46 0 l).trans g

theorem gate.byte (a : LeftEq x (gate y)) (f : Fits x 0 9 (portWord q)) :
    Loop.Reached (Guarded.after x 56 78) y (q && accept (Sensor.byte x)) := by
  have g : x 1=true := by
    have b := f 1 (by decide)
    exact b.trans (by cases q <;> decide)
  have l := (sense.act a g).1
  have r := guard.act l
  rw [sense.byte a f,Guarded.after_after] at r
  exact r

theorem Ready.byte (h : Ready x) (n : Nat) :
    atTurn x (n+1) 0=(atTurn x n 0 && accept (sample x n)) := by
  have a := h.all n
  have b := (gate.byte a.opening.2.1 a.port).2.1
  rw [probe.endTime] at b
  rw [sample.physical,←b,atTurn,Nat.mul_succ,run_add]
  rfl

theorem Ready.byteActive (h : Ready x) (n : Nat) :
    Active x n ↔ x 0=true ∧ ∀ i<n, accept (sample x i)=true := by
  rw [←h.active]
  induction n with
  | zero => simp [atTurn,run]
  | succ n ih =>
    rw [h.byte,Bool.and_eq_true,ih]
    refine ⟨fun ⟨⟨f,g⟩,a⟩ => ⟨f,?_⟩,fun ⟨f,g⟩ =>
      ⟨⟨f,fun _ l => g _ (by omega)⟩,g _ (by omega)⟩⟩
    intro i l
    by_cases e : i=n
    · exact e.symm ▸ a
    exact g _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Sensor
