import Rule30.RecurrentTape

/-!
A gate output selects one of the two programmed bits of a command.
The selected bit becomes the gate output forty turns later. Either
value of a single output cell is tested with every command and every
current bit. The later control tape is identical in every case.
-/
namespace Rule30.Recurrent.Line
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

abbrev Instruction := Bool × Bool
def choose (q : Instruction) (g : Bool) : Bool := if g then q.2 else q.1

def opcode (q : Instruction) : Nat :=
  if q.1 then if q.2 then 858 else 384591 else if q.2 then 280326 else 2721

def op (q : Instruction) : Op :=
  ⟨13,19,opcode q,if q.1 && q.2 then 11 else if q.1 || !q.2 then 10 else 12⟩

set_option maxHeartbeats 8000000 in
theorem op_safe (q : Instruction) : (op q).Safe := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b
  · constructor <;> decide +kernel
  · exact safe
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel

def control (q : Instruction) (y : Row) := (op q).load (clock 39 y)
def signal (g : Bool) := phaseBit (!g)
def Setup (x y : Row) (q : Instruction) (g : Bool) := At x (control q y) (signal g)

/-- The continuation of the tape does not change the two command sites. -/
private theorem sites_ok (q : Instruction) :
    (opcode q).testBit 6 = q.1 ∧ (opcode q).testBit 8 = q.2 := by
  rcases q with ⟨a,b⟩; decide +revert +kernel

theorem control_tail {y : Row} {n : Nat} (h : Tail y n) (q : Instruction) :
    Tail (control q y) (n+40) := op_tail (clock_tail h 39) (op_safe q)

variable {x y : Row} {q : Instruction} {g : Bool}

theorem Setup.command (r : Setup x y q g) : Has x (-19) 19 (opcode q) :=
  (readied (op_safe q) r.base).1

theorem Setup.sites (r : Setup x y q g) : x (-13) = q.1 ∧ x (-11) = q.2 := by
  have h := sites_ok q
  rw [r.command 6 (by decide),r.command 8 (by decide)] at h
  exact h

theorem At.output (r : At x y (signal g)) :
    read (run x 3) 71 = (true,false,!g) ∧ gate x 0 = g := by
  have e : inputs x 0 = (true,false,!g) :=
    (tap (s:=signal g) (x:=x) (fun i hi => r.data i (by omega))).trans (phaseBit_values _)
  refine ⟨e,?_⟩
  rw [local_gate,e]
  cases g <;> rfl

private def width (g : Bool) := if g then 98 else 100

private def startWord (q : Instruction) (g e : Bool) :=
  let z := evolve (join 1 19 (opcode q) (word (signal g))) 4
  if e then z ^^^ (1 <<< 87) else z

private def plan (q : Instruction) (g e : Bool) := parse
  ["33333333333333333333333333333333333331333333333333333333333333333313331333333333333333333333333333333333333333333133333333333333333333133331333333333333333333333333333333333",
   "3333333333333333333333333333113333333133313333333333333313333333333333333333313313133333333331331333333333333333331333333113333333333333333333333331333333333333333333113333311333333",
   "311333331333333331333333333333333333333333333333333333333333333333333331133333333333333333331333333333333333333331333333333333313133333333333333333333333333333333333133333313333",
   "333333333333333331333313331333333333333333311333133333331333333333333133133333333333331133333333313133333133133333333333333333333333333333133333333133333333333333333333313333333313131",
   "333333333333333333313333333313133333333133333333333333333133333313333333333333333333333333333133333313333333333333333333333333333133333313333333333333333333333333333133333313333",
   "33333333333333333333333333333333333333313333313113333313133333131333333333333333333131333333333333333333333133333133333333333333333333333313333333333333333333331333333333333333331",
   "31133333133333333133333333333333333333313333333313133333333133333333333333333133333313333333333333333333333333333133333313333333333333333333333333333133333313333333333333333333331",
   "3333333333333333133333333331133333333313113333333333133133333333133333333133333333333333333333313333333313133333333133333333333333333133333313333333333333333333333333333133333313333",
   "33333333333333333333311333333333133333333333131333333333333333333333333333333133331313333331333331333333333331333333333333333333313333333333331333333313333333333333133333333333333",
   "3333333333333333333333333333333333333333331333333333331313333333333311333333333331333333333333333333333333333333333331313333333333333333331333333113333333333313313333313313333331131",
   "311333331333333331333331313333333333333333333333333133333333333333333331333333333331333333333333333333333333333333333331313333333333333333331333333113333333333313313333313313333331131",
   "3333333333333333133333333133333333333333333333333333333133333333333333333333333133331333333333333333333333333333333333333333333333333333311333333313333333333333133333333333333",
   "3333333333333333333333333333333333333333331333333311333333331313333333333333113331133333333313333331333333333333313333333313133333333133333333333333333133333313333333333333333333331",
   "3333333333333333333333333333331333333333333333333333333333313313313333333333331333333333333313333333333333333333333333333333333333333333333333333133333313333333333333333333331",
   "311333331333333331331333333333333133333333133333331333333333333333333333333333113331133333333313333331333333333333313333333313133333333133333333333333333133333313333333333333333333331",
   "333333333333333331333333333333333313333333311333333311333333331313333333333333113331133333333313333331333333333333313333333313133333333133333333333333333133333313333333333333333333331"][2*index q.1 q.2 g+e.toNat]!

private theorem first_ok (q : Instruction) (g e : Bool) :
    checkSteps (evolve (startWord q g e) 9) (width g) 113 (startWord q g e)
      [true,true,true] = true := by rcases q with ⟨a,b⟩; decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem rest_ok (q : Instruction) (g e : Bool) :
    prepared 39 (width g) (evolve (startWord q g e) 9) (signal (choose q (g ^^ e)))
      (plan q g e) = true := by rcases q with ⟨a,b⟩; decide +revert +kernel

private theorem step_left (r : Setup x y q g) (e : Bool) :
    LeftEq (first (Far.emit x e)) (clock 39 y) := by
  intro i hi
  have same := (readied (op_safe q) r.base).2 i hi
  change run x 13 (i+13-19) = _ at same
  rw [← same,show i+13-19=i-6 by omega,show (13:Nat)=4+9 by decide,run_add,first]
  apply light_cone
  intro j _ hj
  cases e
  · rfl
  · exact if_neg (show j ≠ 72 by omega)

private theorem step_data (r : Setup x y q g) (e : Bool) :
    Has (first (Far.emit x e)) 0 (width g) (evolve (startWord q g e) 9) := by
  have a := (r.command.append r.data).after (m:=113) 4 (by decide)
  have z : Has (Far.emit x e) (-15) 113 (startWord q g e) := by
    cases e
    · exact a
    · exact changed a 87
  have p := sound z (first_ok q g e)
  intro j hj
  rw [p j hj,first,show elapsed [true,true,true] = 9 by decide]
  congr 1
  omega

/-- In the ordinary run e is false. In the diagnostic copy only the
one physical gate output is changed. -/
theorem Setup.write (r : Setup x y q g) (e : Bool) :
    At (fun i => run (Far.emit x e) 516 (i-240)) y (signal (choose q (g ^^ e))) := by
  have p := load_segment (step_left r e) (step_data r e) (by decide) (rest_ok q g e)
  have eq : frame (first (Far.emit x e)) 39 = fun i => run (Far.emit x e) 516 (i-240) := by
    funext i
    unfold frame first
    rw [translate,← run_add]
    congr 1
    omega
  rwa [eq] at p

theorem Setup.next (r : Setup x y q g) : At (frame x 40) y (signal (choose q g)) := by
  have p := r.write false
  simp only [Far.emit,if_neg (by decide : ¬false=true),Bool.xor_false,← run_add] at p
  exact p

end Rule30.Recurrent.Line
