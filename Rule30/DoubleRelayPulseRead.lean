import Rule30.DoubleRelayPulseHop
import Rule30.DoubleRelayWireEdit

/-! Read through a whole signed tape. Each local clock event consumes one
digit. A live sign intervention leaves both the event and the stop test intact. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false

open Recurrent

variable {x : Row} {s : Int} {u v n m : Nat} {d : Digit} {ds : Tape} {q : Bool}

theorem advance (h : At m x ds q) (e : n≤ds.length) :
    ∃ zs r, At m (run x (13*n)) zs r ∧ zs.length+n=ds.length ∧
      site m zs.length=site m ds.length-9*n := by
  induction n generalizing x q ds with
  | zero => exact ⟨ds,q,h,rfl,by simp⟩
  | succ n ih =>
    cases ds with
    | nil => simp at e
    | cons d ds =>
      obtain ⟨zs,r,a,b,c⟩ := ih h.next (by simpa using e)
      rw [Nat.mul_succ,Nat.add_comm (13*n),run_add,List.length_cons]
      have := drift m ds.length
      exact ⟨zs,r,a,by omega,by omega⟩

inductive Scan : Row → Int → Nat → Bool → Prop where
  | done {x s} (h : finish x s=true) : Scan x s 0 (x s)
  | more {x s u v q} (h : finish x s=false) (p : Hop x s u)
      (a : Scan (run x u) (s-9) v q) : Scan x s (u+v) q

theorem Scan.unique {r : Bool} (a : Scan x s u q) (b : Scan x s v r) :
    u=v ∧ q=r := by
  induction a generalizing v r with
  | done h =>
    cases b with
    | done _ => exact ⟨rfl,rfl⟩
    | more e _ _ => simp [h] at e
  | more h p _ ih =>
    cases b with
    | done e => simp [h] at e
    | more _ g w =>
      obtain rfl := p.unique g
      obtain ⟨rfl,rfl⟩ := ih w
      exact ⟨rfl,rfl⟩

theorem scan (h : At m x ds q) : Scan x (site m ds.length) (13*ds.length) (flow ds q) := by
  induction ds generalizing x q with
  | nil =>
    have b : x (site m ([]:Tape).length)=q := by simpa [view,localRow] using h.gate
    rw [flow,←b]
    exact .done (now h).2
  | cons d ds ih =>
    have a := ih h.next
    rw [←drift m ds.length] at a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (13*ds.length),flow]
    exact .more (now h).2 (hop h) a

theorem edit (h : At m x (d::ds) q) :
    Hop (changed m (d::ds) x) (site m (d::ds).length) 2 ∧
    Scan (run (changed m (d::ds) x) 2) (site m ds.length)
      (13*ds.length) (flow ds (!OutPort.sign d q)) := by
  refine ⟨⟨?_,?_⟩,scan h.force⟩
  · rw [List.length_cons,drift];exact (now h.force).1
  intro t e
  have a := (hop h).quiet (11+t) (by omega)
  rw [run_add] at a
  let j := site m (d::ds).length
  have eq (i : Int) (l : i≤j-10) :
      run (changed m (d::ds) x) t i=run (run x 11) t i := by
    refine light_cone (fun k _ u => ?_)
    rw [changed,toggle,if_neg (by unfold j at l;omega)]
  rw [flash,eq _ (by unfold j;omega),eq _ (by unfold j;omega),
    eq _ (by unfold j;omega),eq _ (by unfold j;omega)]
  exact a

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse
