import Rule30.CopperFuseSwitch

/-! For any Binary clock a setup of one original period followed by an odd
stride multiplier transports the full physical table and all tap addresses. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
theorem oddChange {x : Row} {t : Nat} {d : Int}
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

theorem shifted (x : Row) (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm

variable (c : Clock) {p : Nat} (g : p%2=1)

include g in
theorem moved (j : Nat) :
    Rightmost (frame (run c.x c.P) (c.P*p*2^j)) (run c.x c.P) (c.tap j+↑c.P) := by
  have f := (c.change j).after c.P
  rw [Clock.row,shifted] at f
  rw [Nat.mul_comm c.P p,Nat.mul_assoc]
  exact oddChange f g

def delayed (e : Nat) : Clock where
  x := run c.x c.P
  d := c.d+↑c.P
  P := c.P*p
  E := e
  B := c.distance
  H i l := by
    rw [←shifted]
    exact light_cone (fun j v _ => c.fixed p j (by omega))
  L j := by
    rw [show c.d+↑c.P-↑(c.distance j)=c.tap j+↑c.P by unfold Clock.tap;omega]
    exact (moved _ g _).1

theorem carried (e j : Nat) : (delayed c g e).tap j=c.tap j+↑c.P :=
  ((delayed c g e).change j).unique (moved c g j)

theorem keepProgram (e : Nat) {p₀ : CTS.Program} (h : Queue.Binary.Loaded c p₀) :
    Queue.Binary.Loaded (delayed c g e) p₀ := by
  apply Eq.trans _ h
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  have u := c.H (c.d+↑i.val) (by omega)
  rw [frame,show c.d+↑i.val+↑c.P=c.d+↑c.P+↑i.val by omega] at u
  exact u

end Rule30.Copper.Fuse
