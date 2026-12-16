import Rule30.CopperFlagAlarm

/-! Any common odd multiplier of the 128-tick header period preserves
the exact address of the transported rank tap. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
private theorem oddChange {x : Row} {t : Nat} {d : Int}
    (h : Rightmost (frame x t) x d) {p : Nat} (u : p%2=1) :
    Rightmost (frame x (p*t)) x d := by
  have f : Returns x (d+1) t := fun i l => h.2 _ (by omega)
  have z : Returns x d (t+t) := by
    have v := f.twice
    rw [Int.add_sub_cancel] at v
    exact v
  have e : p*t=(t+t)*(p/2)+t := by
    rw [Nat.mul_comm (t+t),Nat.mul_add,←Nat.add_mul,←Nat.succ_mul,
      show (p/2+p/2).succ=p by omega]
  rw [e]
  have r := z.repeatAt (p/2) t
  exact ⟨by rw [r _ (by omega)];exact h.1,fun i l => (r _ (by omega)).trans (h.2 _ l)⟩

private theorem shifted (x : Row) (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

variable (q : Setup) (b : Bool)

def launch := run (start q b) 128

theorem programPresent : Top (launch q b) (header q+128) raw := by
  intro i
  have h := topReturn (literal q b) (header q+↑i) (by omega)
  rw [frame,literal] at h
  rw [launch,show header q+128+↑i=header q+↑i+↑(128:Nat) by omega]
  exact h

variable {p : Nat} (g : p%2=1)

include g in
theorem moved (j : Nat) :
    Rightmost (frame (launch q b) (128*p*2^j)) (launch q b) ((unit q b).tap j+128) := by
  have f := ((unit q b).change j).after 128
  rw [Clock.row,show (unit q b).P=128 from rfl,shifted] at f
  rw [Nat.mul_comm 128 p,Nat.mul_assoc]
  exact oddChange f g

def board (e : Nat) : Clock where
  x := launch q b
  d := header q+128
  P := 128*p
  E := e
  B j := (unit q b).distance j
  H i l := by
    have h : Returns (launch q b) (header q+128) 128 := topReturn (programPresent q b)
    have e := h.repeatAt p 0 i l
    rw [Nat.add_zero,Ruler.origin] at e
    exact e
  L j := by
    have h := (moved q b g j).1
    rw [Clock.tap,show (unit q b).d=header q from rfl] at h
    rw [show header q+128-↑((unit q b).distance j)=header q-↑((unit q b).distance j)+128 by omega]
    exact h

set_option maxRecDepth 4096

theorem tap (e : Nat) : (board q b g e).tap (rank q.k)=pin q+128 := by
  have z := ((board q b g e).change (rank q.k)).unique (moved q b g (rank q.k))
  rw [unitTap] at z
  exact z

theorem loaded (e : Nat) : Queue.Binary.Loaded (board q b g e) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => raw.testBit i.val)=Queue.Fast.raw program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  exact programPresent q b i.val

end Rule30.Copper.Flag
