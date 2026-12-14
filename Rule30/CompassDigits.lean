import Rule30.CompassScanner

/-!
Exact checkpoint words for the scanner. The phase of each word is
fixed before the right word is chosen.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Ruler
open Motion (Tape Left)
open FastReturn (Agree)

def reader : Nat := 0xca1c19724683
def header : Nat := 0x33538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e87
def platform : Nat := 0x3c12a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5
def control : Nat := 0x33538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e87fc25704e47fe8912d032dca228229fcf038fb732305130e5db3e15b61b59b1f24cda4e4246038a5df6fd1e36551e94d29c1d11150f8e6ece6ab6e0efee16bf07f67f6251d7caaa12c52a843cf9e20a1e5326cfde76925940e1107c459f78cfa78cd1affb98e81000d7ecdb18510fb0b4f06ba1708cddb09940ed8444471394512e9ce33779cad155647dddf8159da3bd2853aee9a64e206f0c0c9ee061cc0adfa840b069d4b81bf37e7c2f1c387c8ce141600cf32bdb0e43d7a5166576b5219f5b5ad0942f3e4356b99125ba4cb07eff987f1529cc14a34a81e31dca198ae181aee68f4ddebea1f604893c5e3fdc2bf98626c3a648e7f2
def body : Nat := 0x23538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5

variable {x : Row} {w : Tape} {j : Int}

private theorem pushed {u v : Tape} {k : Nat} (h : Agree u v k) (ops : List Fork.Op) :
    Agree (Fork.load u ops) (Fork.load v ops) (k+ops.length) := by
  induction ops with
  | nil => exact h
  | cons o ops ih =>
    rw [List.length_cons,←Nat.add_assoc]
    cases o with
    | tick a b => exact ih.code_of [(a,b)]
    | take b => exact ih.place_of [b]

set_option maxHeartbeats 16000000
set_option maxRecDepth 14000

theorem reader_eq (w : Tape) (i : Nat) (hi : i<49) :
    arm w i=reader.testBit (48-i) := by
  have e : Agree (bus w) (fun _ => false) 0 := fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  have a : Agree (arm w) (Sensor.receiver (Fork.load (fun _ => false) Fork.script)) 49 :=
    ((pushed e Fork.script).code_of Sensor.readout).place_of Sensor.pad
  have z : ∀ k : Fin 49, Sensor.receiver (Fork.load (fun _ => false) Fork.script) k.val=
      reader.testBit (48-k.val) := by decide +kernel
  exact (a i hi).trans (z ⟨i,hi⟩)

theorem platform_eq (w : Tape) (i : Nat) (hi : i<938) :
    bus w i=platform.testBit (937-i) := by
  have e : ∀ k : Fin 938, Driver.busPrefix k.val=platform.testBit (937-k.val) :=
    by decide +kernel
  rw [← e ⟨i,hi⟩,bus,Driver.busPrefix]
  simp only [hi,if_true]

theorem header_eq (i : Nat) (hi : i<658) : wire i=header.testBit (657-i) := by
  have e : ∀ k : Fin 658, tile k.val=header.testBit (657-k.val) := by decide +kernel
  rw [← wire_eq,sample,if_pos hi]
  exact e ⟨i,hi⟩

private theorem selector : ∀ b : Bool, ReturnMemory.incoming b &&&
    Fork.test (Fork.alternatives b) Fork.script=ReturnMemory.incoming b := by decide +kernel

theorem bus_left (h : Left x (j-1) (arm w)) :
    Left (run x 30) (j-20) (bus w) := by
  have g := Sensor.raw (j:=j-1) (y:=Fork.load (bus w) Fork.script) h
  have k := (Fork.execute g.left (Motion.restrict g.data (selector _))).1
  change Left (run (run x 16) 14) (j-1-12-7) (bus w) at k
  rw [← run_add,show j-1-12-7=j-20 by omega] at k
  exact k

theorem Live.first (h : Live x) : Left (run x 953) 295 (arm (contact false wire)) :=
  (receive h.tape).1

theorem Live.firstBus (h : Live x) : Left (run x 983) 276 (bus (contact false wire)) := by
  have e := bus_left (j:=296) h.first
  rw [← run_add] at e
  exact e

theorem Live.middle (h : Live x) : Left (run x 1791) 146 (contact false wire) := by
  intro i
  have e := (write h.tape).2 i
  rw [shift,show (-1:Int)-i+147=146-i by omega] at e
  exact e

theorem Live.second (h : Live x) : Left (run x 1796) 148 (arm wire) := by
  intro i
  have e := (write h.tape).outbound i
  rw [displaced,← run_add,show (1:Int)-i+147=148-i by omega] at e
  exact e

theorem Live.secondBus (h : Live x) : Left (run x 1826) 129 (bus wire) := by
  have e := bus_left (j:=149) h.second
  rw [← run_add] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
