import Rule30.BobbinRelayRailTwinStageRaceLock

/-!
A sharp period bound for the five-state launcher. The far western
side has the same phase and period for every operand and block count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Lock

variable {x : Tape} {n t i : Nat}

theorem block (h : drop x n=phase i) (k : Nat) :
    Window x (n+713*k) 713 (bits i).testBit := by
  intro j hj
  rw [Nat.add_assoc]
  change drop x n (713*k+j)=_
  rw [h,phase,periodic,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem advanceAux (i : Fin 15) (h : drop x n=phase i.val) :
    drop (scan x) (n+713)=phase (i.val+1) := by
  funext r
  let k := r/713
  let j := r%713
  have lt : j<713 := Nat.mod_lt _ (by decide)
  have split : n+713+r=n+713*(k+1)+j := by unfold k j;omega
  have last : state x (n+713*(k+1))=key i.val := by
    rw [Nat.mul_succ,←Nat.add_assoc,along]
    exact (sameCarry (x:=drop x (n+713*k)) (y:=(bits i.val).testBit) (block h k) _).trans
      (sync _ _)
  have w : Window x (n+713*(k+1)) 713 (fill (key i.val) (bits (i.val+1)).testBit) := by
    intro u hu
    rw [block h _ u hu,Repeat.next_ok]
    have e := congrArg (fun b : Nat => b.testBit u) (span i)
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hu,Bool.true_and] using e
  have e := w.send
  rw [last,Rail.unpack] at e
  rw [drop,split]
  exact e j lt

theorem advance (h : drop x n=phase i) : drop (scan x) (n+713)=phase (i+1) := by
  have ev (i : Nat) : phase (i%15)=phase i := by simp [phase,bits]
  have z := advanceAux (n:=n) (x:=x) ⟨i%15,by omega⟩ (h.trans (ev _).symm)
  have e : phase (i%15+1)=phase (i+1) := by
    rw [←ev (i%15+1),show (i%15+1)%15=(i+1)%15 by omega,ev]
  exact z.trans e

theorem recover (h : drop (steps x t) n=tail) : drop x (n+713*t)=phase t := by
  have a (r : Nat) : drop (passes (steps x t) r) (n+713*r)=phase r := by
    induction r with
    | zero => exact h
    | succ r ih => rw [passes,Nat.mul_succ,←Nat.add_assoc];exact advance ih
  have e := a t
  rw [reverse_cancel] at e
  exact e

theorem remove (k : Nat) : phase (2010*k+18)=phase 3 := by
  unfold phase bits
  rw [show (2010*k+18)%15=3%15 by omega]

end Lock

namespace Stride

def start (k : Nat) := 47+2852*k+713*(2010*k+18)

theorem literal (a : State) (w : List Bool) :
    drop (input a w) (start w.length)=Lock.phase 3 ∧
    Repeats (input a w) (start w.length) 713 := by
  have d := (contact a w).2
  have e := (Plain.traceAt (by unfold ray;omega) d 0).2
  rw [←steps_add,show time w.length+4=2010*w.length+18 by unfold time;omega,
    show ray w.length+20+713*0=47+2852*w.length by unfold ray;omega] at e
  have l := Lock.recover e
  rw [Lock.remove] at l
  refine ⟨l,periodic_from ?_⟩
  rw [Rec.split,start,l]
  funext i
  simp [drop,Lock.phase,periodic]

end Stride
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
