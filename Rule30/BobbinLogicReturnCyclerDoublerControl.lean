import Rule30.BobbinLogicReturnCyclerDoublerPilot

/-! The left pilot's emitted pressure chooses hold versus doubling.
The total charge must balance, so the right pilot supplies a
complement modulo five. Either pilot may have unbounded size. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 14000

def start (s t n : Nat) := pilot s++rep gate n++pilot t
def programmed (s t n : Nat) := issue s++rep gate n++issue t
def score (s t n : Nat) := (s+t)/5+n+2+(if s%5=4 then n+1 else 0)

theorem program (s t n : Nat) :
    Sends (path 0) (start s t n) (path 0) (programmed s t n) := by
  have a := bank 0 n
  rw [show factor 0=1 by rfl,Nat.one_mul] at a
  exact ((prepare s).join a).join (prepare t)

theorem address (s : Nat) : (index s=4) ↔ s%5=4 :=
  ⟨fun e => congrArg Fin.val e,fun e => Fin.ext e⟩

theorem balanced (s t : Nat) (h : (s+t)%5=0) : index ((index s).val+t)=0 := by
  apply Fin.ext
  change (s%5+t)%5=0
  omega

theorem calculated (s t n : Nat) (h : (s+t)%5=0) :
    added 0 s + factor (index s)*n + added (index s) t = score s t n := by
  unfold added factor bonus score
  rw [balanced _ _ h]
  change (0+s)/5+1+(if index (0+s)=4 then 1 else 0) +
    (if index s=4 then 2 else 1)*n + ((s%5+t)/5+1+0)=_
  simp only [Nat.zero_add,address]
  split <;> omega

theorem execute (s t n : Nat) (h : (s+t)%5=0) :
    Sends (path 0) (programmed s t n) (path 0) (rep gate (score s t n)) := by
  have a := fire 0 s
  rw [show (0 : Digit).val+s=s by simp] at a
  have b := (a.join (bank (index s) n)).join (fire (index s) t)
  rw [balanced _ _ h,←Action.rep.add,←Action.rep.add,calculated _ _ _ h] at b
  exact b

theorem control (s t n : Nat) (h : (s+t)%5=0) :
    Sends (paths [0,0]) (start s t n) (paths [0,0]) (rep gate (score s t n)) :=
  (program s t n).thenRun (execute s t n h)

def machine (s t n : Nat) (w : Tape) := Energy.literal 0 (setup [0,0] w++start s t n)

theorem binaryControl (s t n : Nat) (w : Tape) (h : (s+t)%5=0) :
    let x := machine s t n w
    Fifo.read x (stamp x 174) = state w (score s t n) := by
  have d := (supplied [0,0] w).join (control s t n h)
  have e := Scale.closes (p:=0) (q:=0) (a:=setup [0,0] w++start s t n) (i:=frames [0,0])
    (by rw [d.1,closes])
  rw [d.2,show (frames [0,0]).length=174 by rfl] at e
  dsimp only
  rw [Fifo.exact,machine,Energy.install]
  exact e

theorem bit (s n : Nat) (w : Tape) :
    let x := machine s (4*s) n w
    Fifo.read x (stamp x 174) = state w (s+n+2+(if s%5=4 then n+1 else 0)) := by
  have a := binaryControl s (4*s) n w (by omega)
  rw [score,show (s+4*s)/5=s by omega] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
