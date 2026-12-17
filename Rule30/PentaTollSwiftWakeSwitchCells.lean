import Rule30.PentaTollSwiftWakeSwitch

/-!
Raw arithmetic at the three stationary packets. Sites 5 and 7 of
the incoming switch both present the carried bit, two ticks apart.
During addition site 5 emits the literal operand and the sum on
consecutive ticks, with the carry at site 3 on the sum tick.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
open Rule30.Two.Feedback
open Rule30.Packet (evolve)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {x y : Row} {c b : Bool} {w : List Bool}

theorem latchCells (h : Five.Held x y (latch c)) :
    x 7=c ∧ run x 2 5=c := by
  have a : (Five.packet (latch c)).testBit 7=c ∧
      (evolve (Five.packet (latch c)) 2).testBit 3=c := by
    cases c <;> decide +kernel
  exact ⟨(h.data 7 (by decide)).symm.trans a.1,
    ((h.data.after (m:=4) 2 (by decide)) 3 (by decide)).symm.trans a.2⟩

theorem addCells (h : Five.Held x y (add c b)) :
    run x 1 5=b ∧ run x 2 5=(c ^^ b) ∧ run x 2 3=(c && b) := by
  have a : (evolve (Five.packet (add c b)) 1).testBit 4=b ∧
      (evolve (Five.packet (add c b)) 2).testBit 3=(c ^^ b) ∧
      (evolve (Five.packet (add c b)) 2).testBit 1=(c && b) := by
    cases c <;> cases b <;> decide +kernel
  have d := h.data.after (m:=4) 2 (by decide)
  exact ⟨((h.data.after (m:=6) 1 (by decide)) 4 (by decide)).symm.trans a.1,
    (d 3 (by decide)).symm.trans a.2.1,(d 1 (by decide)).symm.trans a.2.2⟩

theorem burstCells (h : Five.Held x y (Key.burst.addr (c,b))) :
    x 5=c ∧ x 4=b ∧ run x 1 5=(!(c && b)) ∧ run x 2 5=(c ^^ b) ∧
      run x 2 3=(!c) := by
  let z := Five.packet (Key.burst.addr (c,b))
  have a : (evolve z 1).testBit 4=(!(c && b)) ∧
      (evolve z 2).testBit 3=(c ^^ b) ∧ (evolve z 2).testBit 1=(!c) := by
    cases c <;> cases b <;> decide +kernel
  have u := EyeLatch.read (q:=c) (b:=b) h
  have d := h.data.after (m:=4) 2 (by decide)
  exact ⟨u.2.1,u.1,((h.data.after (m:=6) 1 (by decide)) 4 (by decide)).symm.trans a.1,
    (d 3 (by decide)).symm.trans a.2.1,(d 1 (by decide)).symm.trans a.2.2⟩

def inputBit (x : Row) (j : Nat) := run x (time j+69538) 5
def stream (x : Row) (j : Nat) := run x (time j+69539) 5
def line (x : Row) (j : Nat) := run x (time j+69539) 3

theorem switchAt (h : Ready x c w) (j : Nat) (l : j≤w.length) :
    run x (time j) 7=carry c w j ∧ run x (time j+2) 5=carry c w j := by
  have u := turn h (3*j)
  rw [relay _ _ _ l,show 69537*(3*j)=time j by unfold time;omega] at u
  rw [run_add]
  exact latchCells u

theorem emits (h : Ready x c w) (j : Nat) (l : j≤w.length) :
    inputBit x j=Line.bit w j ∧ stream x j=sum c w j ∧ line x j=carry c w (j+1) := by
  have u := turn h (3*j+1)
  rw [adder _ _ _ l,show 69537*(3*j+1)=time j+69537 by unfold time;omega] at u
  have e := addCells u
  simp only [←run_add] at e
  rw [inputBit,stream,line,step,sum,show time j+69538=time j+69537+1 by omega,
      show time j+69539=time j+69537+2 by omega]
  exact e

theorem halfAdder (h : Ready x c w) (j : Nat) (l : j≤w.length) :
    let q := run x (time j+2) 5
    stream x j=(q ^^ inputBit x j) ∧ line x j=(q && inputBit x j) := by
  obtain ⟨a,b,d⟩ := emits h j l
  dsimp only
  rw [a,b,d,(switchAt h j l).2,step,sum]
  exact ⟨rfl,rfl⟩

theorem received (h : Ready x c w) (j : Nat) (l : j≤w.length) :
    let t := time j+139074
    run x t 5=(!line x j) ∧ run x t 4=stream x j ∧
    run x (t+1) 5=(!stream x j) ∧ run x (t+2) 3=line x j := by
  have u := turn h (3*j+2)
  rw [receiver _ _ _ l,show 69537*(3*j+2)=time j+139074 by unfold time;omega] at u
  have f := burstCells u
  obtain ⟨_,a,b⟩ := emits h j l
  dsimp only
  rw [a,b,run_add x (time j+139074) 1,run_add x (time j+139074) 2]
  refine ⟨f.1,f.2.1,f.2.2.1.trans ?_,f.2.2.2.2.trans (Bool.not_not _)⟩
  rw [step,sum]
  cases carry c w j <;> cases Line.bit w j <;> rfl

theorem returned (h : Ready x c w) (j : Nat) (l : j<w.length) :
    run x (time (j+1)) 7=line x j ∧
    run x (time (j+1)+2) 5=run x (time j+139074+2) 3 := by
  have u := switchAt h (j+1) l
  rw [u.1,u.2,(received h j (by omega)).2.2.2,(emits h j (by omega)).2.2]
  exact ⟨rfl,rfl⟩

theorem totals (h : Ready x c w) :
    Line.number (stream x) (w.length+1)=Line.number (Line.bit w) w.length+c.toNat := by
  have e (n : Nat) (l : n≤w.length) :
      Line.number (stream x) n+2^n*(carry c w n).toNat=
      Line.number (Line.bit w) n+c.toNat := by
    induction n with
    | zero => simp [Line.number,start]
    | succ n ih =>
      have p := ih (by omega)
      rw [Line.number,Line.number,(emits h n (by omega)).2.1,sum,step,Nat.pow_succ]
      cases a : carry c w n <;> cases b : Line.bit w n <;>
        simp [a,b] at p ⊢ <;> omega
  rw [Line.number,(emits h w.length (by omega)).2.1,last,high]
  exact e _ (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Switch
