import Rule30.BobbinLogicTailSwitchNest
import Rule30.BobbinLogicTailSwitchLive

/-! A finite stream of instructions on the source. An instruction
can use any two-input truth table. Its register is the pair generated
by the previous instruction. Its operand is the other pair, which is
first rewritten by the register before it can be read. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
set_option Elab.async false
set_option maxRecDepth 18000

structure Instruction where
  gate : Bool → Bool → Bool
  operand : Bool

def prolog (g : Bool → Bool → Bool) (c : Code) : Table :=
  fun b d => symbol (!(g b d)) ++ c.prefixWord

def epilog (g : Bool → Bool → Bool) (c : Code) : Table :=
  fun b d => c.suffixWord ++ symbol (g b d) ++ c.clock

def prepare (a : Instruction) (c : Code) : Code :=
  ⟨opening ++ pair start ++ symbol (!a.operand) ++
     pair (fun b => enter b ++ pair (prolog a.gate c b)),
   pair (fun b => pair (epilog a.gate c b) ++ exit b) ++
     symbol a.operand ++ pair stop ++ closing,
   guard (guard [])⟩

theorem layout (a : Instruction) (c : Code) (b : Bool) (w : Data) :
    machine (prepare a c) b w =
      ⟨4,board b a.operand (prolog a.gate c) (epilog a.gate c) w⟩ := by
  simp only [machine,prepare,board,slot,place,core,lead,endBit,List.append_assoc]

theorem stage (a : Instruction) (c : Code) (b : Bool) (w : Data) :
    turns (machine (prepare a c) b w) 44 =
      machine c (a.gate b a.operand) (transform a.operand (transform b w)) := by
  rw [layout,both]
  simp only [machine,core,prolog,epilog,List.append_assoc]

def plan (c : Code) : List Instruction → Code
  | [] => c
  | a::v => prepare a (plan c v)

def evolve : List Instruction → Bool → Data → Bool × Data
  | [],b,w => (b,w)
  | a::v,b,w => evolve v (a.gate b a.operand) (transform a.operand (transform b w))

theorem after (c : Code) (u v : List Instruction) (b : Bool) (w : Data) :
    turns (machine (plan c (u++v)) b w) (44*u.length) =
      machine (plan c v) (evolve u b w).1 (evolve u b w).2 := by
  induction u generalizing b w with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,plan,List.length_cons,Nat.mul_succ,Nat.add_comm,turns.add,
      stage,evolve,ih]

def seed (c : Code) (v : List Instruction) (b : Bool) (w : Data) :=
  Energy.literal 4 (machine (plan c v) b w).ones

theorem report (c : Code) (u v : List Instruction) (b : Bool) (w : Data) :
    let x := seed c (u++v) b w
    read x (stamp x (44*u.length)) = machine (plan c v) (evolve u b w).1 (evolve u b w).2 := by
  dsimp only [seed]
  rw [Fifo.exact,Energy.install]
  exact after c u v b w

theorem rewritten (c : Code) (u v : List Instruction) (a : Instruction) (b : Bool) (w : Data) :
    let x := seed c (u++a::v) b w
    let r := evolve u b w
    let t := plan c v
    read x (stamp x (44*u.length+22)) =
      ⟨4,inner r.1 a.operand (prolog a.gate t) (epilog a.gate t) (transform r.1 r.2) ++ guard []⟩ := by
  have g := report c u (a::v) b w
  dsimp only at g ⊢
  rw [Fifo.exact] at g
  rw [Fifo.exact,turns.add,g,plan,layout,middle]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Switch.Nest
