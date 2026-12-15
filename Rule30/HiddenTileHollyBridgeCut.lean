import Rule30.HiddenTileHollyBridgeSimulation

/-! Diagnostic flip on a live crossing. The old digit at site
2375 selects which of the two appends is lost. The two cases
use precisely the same flip site and the same tick. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Recurrent (frame)
open Fir (view)
open Ivy.Bud (check Stored)

def lane (a b d : Bool) := codeValue [d,b,a]
def spin (i : Value) := act 0 (Holly.entry i)
def old (d : Bool) := spin (lane true true d)
def goal (d : Bool) := act 0 (spin (lane d (!d) d))
def altered (d : Bool) := data (old d) ^^^ 2^5
def planB (d : Bool) : Two.Feedback.Control.Dense.Steps :=
  if d then [(10,"33331")] else [(14,"33331")]
def Split (d : Bool) (ks : Code) :=
  operations (control (hold d))=plan (control (hold d)) 4++(0::0::ks)

variable {x y : Row} {a b d : Bool} {ks : Code}

theorem decomposition (d : Bool) : ∃ks,Split d ks := by
  let m := control (hold d)
  obtain ⟨q,e⟩ := split m 5 8 (by decide)
  have h : (routeKey m (stage m 4) 4).take 2=[0,0] := by
    unfold m
    decide +revert +kernel
  refine ⟨(routeKey m (stage m 4) 4).drop 2++q,?_⟩
  change plan m 8=plan m 4++_
  have p : routeKey m (stage m 4) 4=0::0::(routeKey m (stage m 4) 4).drop 2 := by
    conv => lhs;rw [←List.take_append_drop 2 (routeKey m (stage m 4) 4),h]
    rfl
  have m5 : plan m 5=plan m 4++routeKey m (stage m 4) 4 := by rw [plan,dif_pos (by decide)];rfl
  rw [e,m5,List.append_assoc]
  conv => lhs;rw [p]
  rfl

theorem Split.remain (h : Split d ks) : cost ks=394 := by
  have v := operations.cost (control (hold d))
  rw [h,cost.add,(planned _ 0 (by decide : 4≤8)).1,cost,cost] at v
  change 396+(1+(1+cost ks))=792 at v
  omega

theorem Split.output (h : Split d ks) (a b : Bool) :
    apply ks (act 0 (spin (lane a b d)))=Holly.entry (crossed a b d) := by
  have v := operations.result (control (hold d)) (arrive (label (packedPair a b)))
  rw [h,apply.add,(planned _ _ (by decide : 4≤8)).2,arriveAll,apply,apply,
    control,restored] at v
  rw [(by decide : ∀a b d : Bool,hold d (packedPair a b)=crossed a b d) a b d] at v
  exact v

theorem Split.atCut (h : Split d ks)
    (g : Packet x (turn (hold d) y) (packedPair a b)) :
    Held (view (run x 64402) 2370) (load (0::ks) y) (spin (lane a b d)) := by
  have v : Flight x 5752 (packedPair a b) (hold d) y := ⟨by decide,g⟩
  have w := v.read
  dsimp only at w
  rw [write,h,load.add] at w
  have p := Held.step w
  rw [(planned _ 0 (by decide : 4≤8)).1,(planned _ _ (by decide : 4≤8)).2,arriveAll] at p
  have q := Held.step (a:=[0]) (y:=load (0::ks) y) p
  have u : frame (frame (view (run x (1721+10*5752)) (↑(5752:Nat)-1000)) (99*4))
      (cost [0])=view (run x 64402) 2370 := by
    rw [←Recurrent.frame_add]
    change frame _ 397=_
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [u] at q
  exact q

theorem bit (g : Held x (load (0::ks) y) (old d)) : x 5=d := by
  have l : 5<width (old d) ∧ (data (old d)).testBit 5=d :=
    (by decide : ∀d,5<width (old d) ∧ (data (old d)).testBit 5=d) _
  exact (g.word 5 l.1).symm.trans l.2

theorem veto (g : Held x (load (0::ks) y) (old d)) :
    Held (frame (Mast.flip x 5) 1) (load ks y) (goal d) := by
  have z : Stored (Mast.flip x 5) (batch (cmds 0) (load ks y)) (width (old d)) (altered d) := by
    constructor
    · intro j l
      rw [Mast.flip,if_neg (by omega)]
      exact g.base _ l
    intro i l
    rw [Mast.flip,altered,Nat.testBit_xor,Nat.testBit_two_pow,g.word i l]
    by_cases a : i=5
    · rw [if_pos (by omega),decide_eq_true (by omega),Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  have h : check (width (goal d)) (data (goal d)) (cmds 0) (planB d)
      (width (old d)) (altered d)=true :=
    (by decide +kernel : ∀d,check (width (goal d)) (data (goal d)) (cmds 0) (planB d)
      (width (old d)) (altered d)=true) _
  exact route (Holly.safe 0) z h

theorem Split.alternate (h : Split d ks)
    (g : Held (view x 2370) (load (0::ks) y) (old d)) :
    Packet (run (Mast.flip x 2375) 5135) y (crossed d (!d) d) := by
  have u := Held.step (veto g)
  rw [h.remain,goal,h.output,←Recurrent.frame_add] at u
  have v : frame (Mast.flip (view x 2370) 5) (1+394)=run (Mast.flip x 2375) 5135 := by
    have e : Mast.flip (view x 2370) 5=view (Mast.flip x 2375) 2370 := by
      funext j
      simp only [Mast.flip,view,show 2370+j=2375 ↔ j=5 by omega]
    rw [e]
    funext j
    rw [frame,Fir.view_run,view]
    congr 1 <;> omega
  rwa [v] at u

end Rule30.HiddenTile.Holly.Home.Bridge
