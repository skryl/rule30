import Rule30.WatchHeadShadowCut

/-! Any finite continuation is followed by a pulse on the blank
clock cards. This gives a finite witness of nonreturn below the cut
at every positive multiple of fifteen. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

variable {x : Row} {j : Int} {q : Bool}

def pace (q : Bool) := if q then 158 else 173

theorem travel (h : Live x j q blank) (n : Nat) :
    Live (frame x (n*pace q)) (j-233*↑n) q blank := by
  induction n with
  | zero => simpa only [Nat.zero_mul,origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using h
  | succ n ih =>
    rw [Nat.succ_mul,add,show j-233*↑(n+1:Nat)=j-233*↑n-233 by omega]
    exact ih.step

theorem marked (h : unit q x j) : x (j+1)=true := by
  have a := h 1 (by decide)
  rw [Int.natCast_one] at a
  rw [←a]
  cases q <;> rfl

theorem clear (h : Deck x j 8 blank) (n : Nat) (l : 0<n) :
    x (j-233*↑(15*n:Nat)+1)=false := by
  let k := 233*(15*n)-2
  have a := deckRead h k
  rw [show j-1-↑k=j-233*↑(15*n:Nat)+1 by unfold k;omega,read_blank,
    show 232-k%233=1 by unfold k;omega,Card.samePhase _ (r:=1)
      (by unfold k;omega)] at a
  rw [a]
  decide +kernel

theorem repeatAbove {d : Int} {p : Nat} (h : ∀ i≥d,frame x p i=x i)
    (n t : Nat) : ∀ i≥d,frame x (t+p*n) i=frame x t i := by
  have f (n : Nat) : ∀ i≥d,frame x (p*n) i=x i := by
    induction n with
    | zero => rw [Nat.mul_zero,origin];exact fun _ _ => rfl
    | succ n ih =>
      rw [Nat.mul_succ,add]
      exact fun i l => (same ih _ i l).trans (h i l)
  rw [Nat.add_comm,add]
  exact same (f n) t

namespace Receiver

variable (e : Receiver)

def time := e.launch+elapsed e.first e.jobs
def tip := e.exit-962*↑e.jobs.length
def result := answer e.first e.jobs

theorem terminal : Live (frame e.seed e.time) e.tip e.result blank := by
  rw [time,add]
  exact carry e.jobs e.arrives

def bound (n : Nat) := 4+e.span+962*e.jobs.length+3495*n

theorem noReturn (n : Nat) (l : 0<n)
    (h : ∀ i≥e.j-1-↑(e.bound n),frame e.seed (15*n) i=e.seed i) : False := by
  let i := e.tip-233*↑(15*n:Nat)+1
  have b : frame e.seed (e.time+15*n*pace e.result) i=true := by
    rw [add]
    exact marked (travel e.terminal (15*n)).1
  have g : (e.j-1-↑(e.bound n))≤i := by unfold bound i tip exit;omega
  rw [repeatAbove h (pace e.result) e.time i g] at b
  exact Bool.false_ne_true ((clear e.terminal.2 n l).symm.trans b)

end Receiver

end Rule30.HeadShadow
