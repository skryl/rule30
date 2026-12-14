import Rule30.QuickLibraryPulseLoopStep
import Rule30.QuickLibraryPulseProgram

/-!
The same prepared left half works for every valid register and
payload. The program clock and all data have an exact row invariant.
The register is the previously computed bit at site two.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Loop
open Packet
open Steer.Motor (Above)
open Watched.Control (Rail)

def Cmd.wind (c : Cmd) (p : Rail) : Nat → Rail
  | 0 => p
  | n+1 => pull (c.wind p n) (c.pair (51-n))

def Cmd.emit (c : Cmd) (p : Rail) : Rail := fun i =>
  if i<52 then c.code.testBit (51-i) else c.wind p 52 (i-52)

def Armed (x : Row) (c : Cmd) (w : Nat) := Above x (-52) (c.input w)

structure Ready (x : Row) (c : Cmd) (p : Rail) (b : Bool) (w : Nat) : Prop where
  register : Reg b w
  program : Left x 0 (c.emit p)
  data : Above x 0 w

variable {x : Row} {b : Bool} {c : Cmd} {p q : Rail} {w n m t : Nat}

theorem Ready.armed (h : Ready x c p b w) : Armed x c w := by
  have instr : Has x (-52) 52 c.code := by
    intro k hk
    have e := h.program (51-k)
    rw [Cmd.emit,if_pos (by omega),show 51-(51-k)=k by omega,
      show (0:Int)-1-↑(51-k)= -52+↑k by omega] at e
    exact e.symm
  exact Above.prepend instr h.data

theorem Armed.atTime (h : Armed x c w) (t : Nat) :
    Above (run x t) (-52+↑t) (evolve (c.input w) t) := Above.after h t

theorem Ready.clock (h : Ready x c p b w) (le : t≤52) :
    Left (run x t) (-52+↑t) (c.wind p (52-t)) := by
  induction t with
  | zero =>
    intro i
    have e := h.program (i+52)
    rw [Cmd.emit,if_neg (by omega),Nat.add_sub_cancel,
      show (0:Int)-1-↑(i+52:Nat)= -52+↑(0:Nat)-1-↑i by omega] at e
    exact e
  | succ t ih =>
    have q := ih (by omega)
    rw [show 52-t=51-t+1 by omega,Cmd.wind,show 51-(51-t)=t by omega] at q
    have e := h.register.shield c (t:=t) (by omega)
    rw [←h.armed.atTime t 0,←h.armed.atTime t 1,Int.natCast_zero,Int.add_zero] at e
    rw [show 52-(t+1)=51-t by omega,
      show (-52:Int)+↑(t+1:Nat)= -52+↑t+1 by omega]
    exact q.next e

theorem Ready.execute (h : Ready x c p b w) :
    run x 52=seed p (c.next w) :=
  whole (h.clock (t:=52) (by decide)) (h.armed.atTime 52)

theorem Ready.control (h : Ready x c p b w) :
    x 2=b := (h.data 2).trans h.register.bit

theorem Ready.probe (h : Ready x .probe p b w) :
    run x 12 10=sense w ∧
    run x 26 2=(!b && run x 12 10) ∧
    run x 39 2=(!run x 26 2) ∧ run x 52 2=run x 26 2 := by
  have d : run x 12 10=sense w := h.armed.atTime 12 50
  have a : run x 26 2=(!b && sense w) :=
    (h.armed.atTime 26 28).trans h.register.writes
  have v : run x 52 2=(!b && sense w) :=
    (h.armed.atTime 52 2).trans (h.register.next .probe).bit
  rw [d,a,v]
  exact ⟨rfl,rfl,(h.armed.atTime 39 15).trans h.register.inverts,rfl⟩

private theorem same_wind (h : Same p q n) (c : Cmd) (r : Nat) :
    Same (c.wind p r) (c.wind q r) n := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Cmd.wind,Cmd.wind];exact ih.pull _

private theorem same_emit (h : Same p q n) (c : Cmd) :
    Same (c.emit p) (c.emit q) (52+n) := by
  intro j hj
  rw [Cmd.emit,Cmd.emit]
  split
  · rfl
  exact same_wind h _ _ _ (by omega)

abbrev Script := Nat → Cmd

def build (s : Script) (k : Nat) : Nat → Rail
  | 0 => fun _ => false
  | r+1 => (s k).emit (build s (k+1) r)

def tape (s : Script) (k i : Nat) := build s k (i+1) i
def start (s : Script) (w : Nat) := seed (tape s 0) w

def word (s : Script) (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => (s k).next (word s w k)

def control (s : Script) (w k : Nat) := (word s w k).testBit 2

private theorem converge (s : Script) (k : Nat) (le : n≤m) :
    Same (build s k n) (build s k m) (52*n) := by
  induction n generalizing k m with
  | zero => intro i hi;omega
  | succ n ih =>
    obtain ⟨a,rfl⟩ : ∃ a, m=a+1 := ⟨m-1,by omega⟩
    rw [build,build,show 52*(n+1)=52+52*n by omega]
    exact same_emit (ih _ (by omega)) _

private theorem agrees (s : Script) (k n : Nat) : Same (build s k n) (tape s k) (52*n) := by
  intro i hi
  have a := converge s k (n:=n) (m:=n+i+1) (by omega) i hi
  have b := converge s k (n:=i+1) (m:=n+i+1) (by omega) i (by omega)
  exact a.trans b.symm

theorem supply (s : Script) (k : Nat) : tape s k=(s k).emit (tape s (k+1)) := by
  funext i
  exact same_emit (agrees s (k+1) i) _ i (by omega)

theorem Reg.repeated (h : Reg b w) (s : Script) (k : Nat) :
    Reg (control s w k) (word s w k) := by
  induction k with
  | zero => rw [control,word,h.bit];exact h
  | succ k ih =>
    have a := ih.next (s k)
    rw [control,word,a.bit]
    exact a

theorem Reg.update (h : Reg b w) (s : Script) (k : Nat) :
    control s w (k+1)=(s k).out (control s w k) (sense (word s w k)) :=
  ((h.repeated s k).next (s k)).bit

theorem staged (s : Script) (k : Nat) (h : Reg b w) :
    Ready (seed (tape s k) w) (s k) (tape s (k+1)) b w :=
  ⟨h,by rw [supply s k];exact seed_left _ _,seed_data _ _⟩

theorem orbit (s : Script) (h : Reg b w) (k : Nat) :
    run (start s w) (52*k)=seed (tape s k) (word s w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih,word]
    exact (staged s k (h.repeated s k)).execute

theorem running (s : Script) (h : Reg b w) (k : Nat) :
    Ready (run (start s w) (52*k)) (s k) (tape s (k+1)) (control s w k) (word s w k) := by
  rw [orbit s h]
  exact staged s k (h.repeated s k)

theorem feedback (s : Script) (h : Reg b w) (k : Nat) (hc : s k=.probe) :
    let x := start s w
    let t := 52*k
    run x (t+26) 2=(!run x t 2 && run x (t+12) 10) ∧
    run x (t+39) 2=(!run x (t+26) 2) ∧ run x (t+52) 2=run x (t+26) 2 := by
  have a := running s h k
  rw [hc] at a
  simp only [run_add,a.control]
  exact a.probe.2

end Rule30.Quick.Seven.Library.Pulse.Loop
