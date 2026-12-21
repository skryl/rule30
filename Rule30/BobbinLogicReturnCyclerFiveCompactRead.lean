import Rule30.BobbinLogicReturnCyclerFiveCompact

/-!
The very next two write phases on the same run uniquely encode
the next base-25 digit. The quotient has not been reloaded.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact
open Action (rep act)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def offset (i : Digit) : Digit :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 1
  | _ => 0

def decode (a b : Digit) : Nat :=
  let r := 0-a
  5*(3*(b-offset r)).val+r.val

def fast (n : Nat) :=
  let u := Exact.sendFast 4 (store (2*n)++final)
  decode u.write (Exact.sendFast u.write u.ones).write

theorem small (r : Fin 25) : fast r.val=r.val := by decide +revert +kernel

theorem same (n : Nat) :
    Branch.Same 2 (store (2*n)++final) (store (2*(n%25))++final) := by
  have h : 2*n=25*(2*(n/25))+2*(n%25) := by omega
  rw [h,store,rep.add,rep.mul]
  intro s l
  have g : act (rep (rep unit 25) (2*(n/25))) s=s :=
    (Scale.copies ⟨Action.order unit s 2 l,rfl⟩ _).1
  rw [Action.append,Action.append,g,Action.append]
  rfl

theorem identify (n : Nat) :
    decode (turns (board final (2*n)) 1).write (turns (board final (2*n)) 2).write=n%25 := by
  have e := small ⟨n%25,by omega⟩
  dsimp only [fast] at e
  rw [Exact.sendFast.eq,Exact.sendFast.eq] at e
  have a := congrArg State.write (Block.follows 4 _ _ 1 (same n).drop)
  have b := congrArg State.write (Block.follows 4 _ _ 2 (same n))
  rw [board,a,b]
  exact e

theorem readout (n : Nat) :
    let w := input n
    decode (Fifo.read w (stamp w 21)).write (Fifo.read w (stamp w 22)).write=n%25 := by
  dsimp only
  rw [Fifo.exact,Fifo.exact,input,tape,Energy.install,show 21=20+1 from rfl,
      show 22=20+2 from rfl,turns.add _ 20 1,turns.add _ 20 2,←board,next]
  exact identify n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five.Compact
