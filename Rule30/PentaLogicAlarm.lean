import Rule30.PentaLogicClock

/-! The same gate and clock work for all eight cases. Exactly the
generated singleton read is edited in the diagnostic runs. -/
namespace Rule30.Penta.Logic
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Verdict movie)
set_option Elab.async false

def producer (a b : Bool) : Fin 5 :=
  if a && b then 2 else if a || b then 4 else 3

def block (p a b : Bool) (k : Nat) :=
  Needle.write (program p) (scene p a b) k (observer (row p a b) k)

theorem issue (p a b : Bool) :
    let i := producer a b
    let x := row p a b
    let e := (observer x i.val).extent
    e≤5 ∧ (observer x (i.val+1)).extent=6 ∧
      (block p a b i.val)[5-e]?=some (output p a b) := by
  dsimp only
  let i := producer a b
  have z : block p a b i.val=Veil.issue (program p) i.val
      ((tape p a b i.val).head?.getD false) := by
    rw [block,Needle.write,Needle.head,head p a b ⟨i.val,by omega⟩]
  rw [z,date p a b ⟨i.val,by omega⟩,date p a b ⟨i.val+1,by omega⟩]
  cases p <;> cases a <;> cases b <;> decide +kernel

theorem alarm (p a b : Bool) :
    Column.detects (row p a b) ↔ Halts CTS.next CTS.halted (initial p a b) := by
  rw [halts,←Bool.not_eq_true']
  exact (signal p a b).1.detects

theorem flipped (p a b : Bool) :
    (∃v,Pin.Passage.pair (movie (row p a b) 1312 221428) v) ↔
      ¬Halts CTS.next CTS.halted (initial p a b) := by
  rw [(signal p a b).2.detects,halts]
  cases output p a b <;> decide

theorem gate (p a b : Bool) :
    Column.detects (row p a b) ↔ (if p then !(a && b) else (a ^^ b))=true := by
  rw [alarm,halts]
  cases p <;> cases a <;> cases b <;> decide

theorem heard (p a b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (row p a b) u ↔ output p a b=false ∧ 447079=u := by
  rw [row,Tidepool.heard _ Channel.authorized.slot,Channel.ordinary (packed p a b),certificate,
    Bool.xor_false,Bool.not_eq_true',show Pin.due 6872=447079 by decide +kernel]

theorem causal (p a b : Bool) :
    tape p a b 5=[output p a b] ∧
    observer (row p a b) 5=⟨6,640⟩ ∧
    run (row p a b) 1312 221428=output p a b ∧
    (Column.detects (row p a b) ↔ Halts CTS.next CTS.halted (initial p a b)) ∧
    Verdict (fun u => run (row p a b) u 2) (!output p a b) 447079 ∧
    Verdict (movie (row p a b) 1312 221428) (output p a b) 447079 :=
  ⟨(born p a b).2,shared p a b,contact p a b,alarm p a b,signal p a b⟩

end Rule30.Penta.Logic
