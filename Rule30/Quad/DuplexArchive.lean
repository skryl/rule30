import Rule30.Quad.DuplexClock

/-!
Every old record sees both writes and its receiver again while
the leading end of the scan enters a new record. Timing is measured
from a common launch. Each occurrence is on the same designated rays.
-/
namespace Rule30.Quad.Duplex
open Ruler

/-- Starting at the second write, observe the addressed pair and
the receiving station's command, incoming pair and selected write. -/
structure Receipt where
  d : Bool
  e : Bool
  q : Bool
  receiverD : Bool
  receiverE : Bool
  nextD : Bool
  nextE : Bool

def inspect (x : Row) (j : Int) : Receipt :=
  ⟨x (j-2),x (j-4),frame x 20 (j-36),frame x 20 (j-38),frame x 20 (j-40),
    frame x 22 (j-38),frame x 22 (j-40)⟩

def expect (d e q : Bool) (r : Op) : Receipt :=
  ⟨d,e,q,r.d,(code r.f).e,r.d ^^ !q,(code r.f).e ^^ q⟩

structure Visit (x : Row) (j : Int) (g r : Op) (q : Bool) : Prop where
  before : x (j-2)=(!g.d) ∧ x (j-4)=(code g.f).e
  written : frame x 2 (j-2)=g.d ∧ frame x 2 (j-4)=(code g.f).e
  retained : frame x 11 (j-2)=frame x 2 (j-2) ∧ frame x 11 (j-4)=frame x 2 (j-4)
  control : frame x 11 j=q
  after : inspect (frame x 13) j=expect (g.d ^^ !q) ((code g.f).e ^^ q) (eval g.f g.d q) r

variable {x y : Row} {j : Int} {b q : Bool} {i k m n : Nat} {g r : Op} {w : List Op}

theorem inspect_copy (h : ∀ k,j-40≤k → k≤j+8 → y k=x k) : inspect y j=inspect x j := by
  have e (t : Nat) (k : Int) (a : j-40≤k) (c : k+2*t≤j+8) : frame y t k=frame x t k :=
    light_cone (fun _ l u => h _ (by omega) (by omega))
  rw [inspect,inspect,h _ (by omega) (by omega),h _ (by omega) (by omega),
    e _ _ (by omega) (by omega),e _ _ (by omega) (by omega),e _ _ (by omega) (by omega),
    e _ _ (by omega) (by omega),e _ _ (by omega) (by omega)]

theorem Visit.copy (h : Visit x j g r q) (e : ∀ k≥j-40,y k=x k) : Visit y j g r q := by
  constructor
  · rw [e _ (by omega),e _ (by omega)]
    exact h.before
  · rw [Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
    exact h.written
  · rw [Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega),
      Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
    exact h.retained
  · rw [Ruler.same e _ _ (by omega)]
    exact h.control
  rw [inspect_copy (x:=frame x 13) (fun _ a _ => Ruler.same e _ _ a)]
  exact h.after

theorem receive (h : Machine (frame x 9) (j-36) b q w) :
    inspect x j=expect (x (j-2)) (x (j-4)) q (head w) := by
  have a := h.wait.active
  have c := a.bits.1
  have d := a.data
  have p := a.write
  rw [←add,show j-36-2=j-38 by omega,show j-36-4=j-40 by omega] at d
  rw [←add] at c
  rw [←add,←add,show j-36-2=j-38 by omega,show j-36-4=j-40 by omega] at p
  rw [inspect,expect,c,d.2.1,d.2.2.2,p.1,p.2]

theorem Machine.receipt (h : Machine x j b q w) (u v r : Bool) :
    let f := (head w).f
    let d := (head w).d ^^ u
    let c := q ^^ v
    inspect (finalWrite x j u v r) j=
      expect (d ^^ !c) ((code f).e ^^ c ^^ r) (eval f d (c ^^ r)) (head (w.drop 1)) := by
  obtain ⟨a,_,_,_,s,p,l,_⟩ := h.response u v r
  dsimp only
  rw [receive (h.resume u v r),p,l,a,s]

theorem Machine.visit (h : Machine x j b q w) :
    Visit x j (head w) (head (w.drop 1)) q := by
  refine ⟨⟨h.first.data.2.1,h.first.data.2.2.2⟩,h.first.write,?_,h.wait.active.bits.1,?_⟩
  · rw [h.first.write.1,h.first.write.2]
    exact ⟨h.wait.active.data.2.1,h.wait.active.data.2.2.2⟩
  simpa only [normal,Bool.xor_false] using h.receipt false false false

theorem sweep (q : Bool) (w : List Op) (e : i≤m) (l : k≤level i) :
    Visit (frame (initial q w) (epoch m-epoch i+22*k))
      (cursor 0 k) (instr w k) (instr w (k+1)) (cue w q k) := by
  have h := ((start q w).run k).visit
  rw [List.drop_drop] at h
  have b : slot i≤cursor 0 k := by unfold slot cursor;omega
  exact h.copy (fun _ a => replay (fixed q w) e _ _ (by omega))

theorem archive (q : Bool) (w : List Op) (e : i≤m) :
    Visit (frame (initial q w) (epoch m)) (slot i)
      (instr w (level i)) (instr w (level i+1)) (cue w q (level i)) := by
  have a := sweep q w e (Nat.le_refl _)
  rw [show epoch m-epoch i+22*level i=epoch m from Nat.sub_add_cancel (epoch_le e)] at a
  exact a

end Rule30.Quad.Duplex
