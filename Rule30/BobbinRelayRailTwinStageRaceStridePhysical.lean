import Rule30.BobbinRelayRailTwinStageRaceLockRun

/-!
One changed contact, at the first live feedback instruction, selects
a different terminal race after arbitrarily many intervening rounds.
The untouched row is defined independently and has a fixed monitor.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stride

theorem firstLow (a : State) (w : List Bool) (pos : 0<w.length) :
    (∀j,134*w.length≤133*j → j<2*w.length →
      Rule30.run (row (input a w)) (clock j) (watch j)=true) ∧
    Rule30.run (row (input a w)) (clock (2*w.length)) (watch (2*w.length))=(!bit a w) ∧
    ((∀j,134*w.length≤133*j → Rule30.run (row (input a w)) (clock j) (watch j)=true) ↔
      bit a w=false) := by
  have miss := hit (j:=2*w.length) a w pos (by omega) (Or.inr (by omega))
  simp only [Nat.lt_irrefl,decide_false,Bool.or_false] at miss
  refine ⟨fun j u l => ?_,miss,fun h => ?_,fun h j u => ?_⟩
  · rw [hit _ _ pos u (Or.inr (by omega)),decide_eq_true l,Bool.or_true]
  · have e := miss.symm.trans (h _ (by omega))
    cases v : bit a w
    · rfl
    rw [v] at e;contradiction
  rw [hit _ _ pos u (Or.inl h),h];rfl

def dispatch (a : State) (b v : Bool) :=
  Five.apply (pad b) ((Five.Op.branch v).eval (Five.Emit.payload a))

theorem first (a : State) (b : Bool) (w : List Bool) :
    let x := steps (input a (b::w)) 14
    Five.Holds x 23 (Five.Emit.payload a) ∧ x 27=Five.Emit.out a ∧
    drop x 28=Five.branchRest (Five.load (pad b) (feed w)) := by
  obtain ⟨h,d⟩ := entry a (b::w)
  exact Five.Emit.emit (by decide) h d

theorem change (a : State) (b v : Bool) (w : List Bool) :
    let y := replace (steps (input a (b::w)) 14) 27 v
    Five.Holds (steps y 1996) 2854 (dispatch a b v) ∧
    drop (steps y 1996) 2858=feed w := by
  let y := replace (steps (input a (b::w)) 14) 27 v
  obtain ⟨h,_,d⟩ := first a b w
  have e : Five.Holds y 23 (Five.Emit.payload a) :=
    fun i hi => (if_neg (show 23+i≠27 by omega)).trans (h i hi)
  have t : drop y 28=Five.branchRest (Five.load (pad b) (feed w)) := by
    funext i
    unfold y
    rw [drop,replace,if_neg (by omega)]
    exact congrFun d i
  have c := Five.branch (by decide) e t
  have z : y (23+4)=v := if_pos rfl
  rw [z] at c
  have g := Five.run (pad b) (by decide) c.1 c.2
  obtain ⟨time,width,_⟩ := pad_ok b a
  rw [time,width,←steps_add] at g
  exact g

theorem changedContact (a : State) (b v : Bool) (w : List Bool) :
    let y := replace (steps (input a (b::w)) 14) 27 v
    steps y (2010*(w.length+1)) (ray (w.length+1))=bit (dispatch a b v) w ∧
    drop (steps y (2010*(w.length+1))) (ray (w.length+1)+1)=supply 0 := by
  obtain ⟨u,d⟩ := change a b v w
  obtain ⟨u,d⟩ := execute (by decide) u d
  have r := Source.release (by omega) u (s:=supply 0) d
  rw [←steps_add,←steps_add,show 1996+(2010*w.length+14)=2010*(w.length+1) by omega,
    show 2854+2852*w.length+25=ray (w.length+1) by unfold ray;omega,
    show 2854+2852*w.length+26=ray (w.length+1)+1 by unfold ray;omega] at r
  exact r

theorem diagnostic (a : State) (b v : Bool) (w : List Bool) (j : Nat)
    (ready : 134*(w.length+1)≤133*j) (l : bit (dispatch a b v) w=false ∨ j≤2*(w.length+1)) :
    Rule30.run (Rec.trial (row (input a (b::w))) 14 (-13) v) (clock j-14) (watch j)=
      (!bit (dispatch a b v) w || decide (j<2*(w.length+1))) := by
  obtain ⟨c,d⟩ := changedContact a b v w
  have z := live (by omega) ready d (by rw [c];exact l)
  rw [c,←steps_add,show 2010*(w.length+1)+(clock j-time (w.length+1))=clock j-14
    by unfold clock time;omega] at z
  have f := Rec.placed (input a (b::w)) 27 14 v (clock j) (edge j) (by unfold clock;omega)
  rw [coordinate,Rec.edited,run_eq _ 14,run_eq] at f
  exact f.symm.trans z

def idle (m : Nat) := List.replicate (2*m) false

theorem alternate (m : Nat) (v : Bool) :
    bit (dispatch 0 false v) (idle m)=(!v) := by
  induction m with
  | zero => cases v <;> decide +kernel
  | succ m ih =>
    have eq (u : Bool) :
        next (next (dispatch 0 false u) false) false=dispatch 0 false u := by
      cases u <;> decide +kernel
    rw [idle,Nat.mul_succ,List.replicate_succ,List.replicate_succ,bit,state,state,eq]
    exact ih

theorem observable (m : Nat) :
    let w := false::idle m
    let k := w.length
    Rule30.run (row (input 0 w)) 14 (-13)=false ∧
    Rule30.run (row (input 0 w)) (clock (2*k)) (watch (2*k))=false ∧
    ∀j,134*k≤133*j →
      Rule30.run (Rec.trial (row (input 0 w)) 14 (-13) true) (clock j-14) (watch j)=true := by
  have h := (first 0 false (idle m)).2.1
  rw [←run_eq] at h
  refine ⟨h,?_,?_⟩
  · have q := (firstLow 0 (false::idle m) (by simp)).2.1
    have b : bit 0 (false::idle m)=true := by
      change bit (next 0 false) (idle m)=true
      rw [show next 0 false=dispatch 0 false false by decide +kernel,alternate]
      rfl
    rw [b] at q
    exact q
  intro j u
  have e := diagnostic 0 false true (idle m) j u (Or.inl (alternate m true))
  rw [alternate] at e
  exact e

end Stride
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
