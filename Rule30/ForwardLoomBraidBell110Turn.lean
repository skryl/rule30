import Rule30.ForwardLoomBraidBell110Table

/-! The incoming arm can be changed at a single physical site.
This leaves all later western commands intact. -/
namespace Rule30.ForwardLoom.Braid.Bell110
open Pulse110 (Phase Holds stored)
open Packet (Has)
open Routing.Op (LeftEq readied)
open Plan.Packed (join)

def mid (x : Row) := view (run x 17) (-9)
def finish (x : Row) := view (run x 22) (-9)
def next (x : Row) := view (run x 39) (-18)
def instruction (y : Row) := send.load (receive.load y)
def Ready (x : Row) (s : Phase) := Holds x s.data

variable {x y : Row} {s : Phase}

theorem pinValue (s : Phase) (d : Bool) : (pin s d).testBit 8=d := by
  cases s <;> cases d <;> decide

theorem emit (l : LeftEq x (send.load y)) (h : Ready x s) :
    LeftEq (mid x) y ∧ Ready (mid x) (stage s) ∧ allowed s (mid x 8) := by
  obtain ⟨cmd,k⟩ := readied safeSend l
  have eq : send.turn x=mid x := by
    funext i
    change run x 17 (i+17-26)=run x 17 (-9+i)
    congr 1
    omega
  rw [←eq]
  refine ⟨k,Relay.act (k:=8) cmd h (by decide) (sent s),?_,?_⟩
  · intro z
    subst s
    have a := Relay.act (k:=9) (m:=9) cmd h (by decide) high
    exact (a 8 (by decide)).symm.trans (pinValue _ _)
  intro z
  subst s
  have a := Relay.act (k:=9) (m:=9) cmd h (by decide) rise
  exact (a 8 (by decide)).symm.trans (pinValue _ _)

theorem ninth (h : Ready x s) : Has x 0 9 (pin s (x 8)) := by
  have a : Has x (0+↑(8:Nat)) 1 (x 8).toNat := by
    intro i g
    rw [show i=0 by omega]
    cases e : x 8 <;> simp [e]
  have f : ∀d : Bool,join 1 8 (stored s.data) d.toNat=pin s d := by
    cases s <;> decide
  have r := Packet.Has.append h a
  rwa [f] at r

theorem act (l : LeftEq x (receive.load y)) (h : Ready x s) :
    LeftEq (finish x) y ∧ Holds (finish x) (Pulse110.step (x 8) s.data) := by
  obtain ⟨cmd,k⟩ := readied safeReceive l
  have eq : receive.turn x=finish x := by
    funext i
    change run x 22 (i+22-31)=run x 22 (-9+i)
    congr 1
    omega
  rw [←eq]
  exact ⟨k,Relay.act (k:=12) cmd (ninth h) (by decide) (received s (x 8))⟩

theorem force (l : LeftEq x (receive.load y)) (h : Ready x s) (v : Bool) :
    let z := finish (edit x 8 v)
    LeftEq z y ∧ Holds z (Pulse110.step v s.data) := by
  have a : LeftEq (edit x 8 v) (receive.load y) := by
    intro i g
    rw [edit,if_neg (by omega)]
    exact l i g
  have b : Ready (edit x 8 v) s := by
    intro i g
    rw [edit,if_neg (by omega)]
    exact h i g
  have z := act a b
  rwa [show edit x 8 v 8=v by simp [edit]] at z

theorem combine (x : Row) : finish (mid x)=next x := by
  funext i
  rw [finish,mid,view_run,view,view,next,view,←run_add]
  congr 1 <;> omega

theorem regenerate (l : LeftEq x (instruction y)) (h : Ready x s) :
    LeftEq (next x) y ∧ Ready (next x) (lap s) := by
  obtain ⟨m,n,r⟩ := emit (y:=receive.load y) l h
  have z := act m n
  rwa [combine,route r] at z

end Rule30.ForwardLoom.Braid.Bell110
