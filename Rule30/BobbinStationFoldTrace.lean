import Rule30.BobbinStationFoldPlan

/-!
Every selected source high, in order, has a fixed physical counterpart.
The two sampled crossings can precede every possible detector report.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
open Array (read store moment times)
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open Flight (span site)
set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def sample (x : Row) (r : Point) := run x r.1 r.2
def localSample (m n k : Nat) (s : Word) (p q : Bool) (r : Point) :=
  copy m n k s p q r.1 r.2

variable (m n k : Nat) (s : Word) (p q : Bool)

private theorem cells (u : Word) (bound : Array.depth (u++s)≤m) :
    (reads u.length s.length).map (localSample m n k (u++s) p q)=s ∧
    (writes u.length s.length).map (localSample m n k (u++s) p q)=
      stages (state (p && q) u) s := by
  induction s generalizing u with
  | nil =>
    rw [List.append_nil] at bound ⊢
    simp only [List.length_nil,reads,writes,List.map_cons,List.map_nil,stages,localSample]
    exact ⟨trivial,congrArg (fun a => [a]) (finalSignal m n k u p q bound)⟩
  | cons d s ih =>
    have next := ih (u++[d]) (by simpa using bound)
    rw [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,extend]
      at next
    have a := record m n k (u++d::s) p q bound (show u.length<(u++d::s).length by simp)
    dsimp only at a
    rw [List.take_left,List.getElem_append_right (by omega)] at a
    simp only [Nat.sub_self,
      List.getElem_cons_zero] at a
    simp only [List.length_cons,reads,writes,List.map_cons,stages,next.1,next.2,localSample]
    rw [a.1,a.2.1,a.2.2.1,a.2.2.2.1]
    exact ⟨rfl,rfl⟩

theorem trace (bound : Array.depth s≤m) :
    (plan m n k s.length).map (sample (input m n s p q))=
      Action.result (p::q::s) (Array.Source.circuit s.length) := by
  obtain ⟨a,b,_,_,c⟩ := raw s p q
  have z : 7616≤store s := by unfold store Array.read;omega
  have f := (seen m n k s p q bound _ _ (by omega)).trans a
  have g := (seen m n k s p q bound _ _ (by omega)).trans b
  have h := (seen m n (k+1) s p q bound _ _ (by omega)).trans c
  have u := (cells m n k s p q [] bound).1
  have v := (cells m n (k+1) s p q [] bound).2
  simp only [List.length_nil,List.nil_append,show state (p && q) []=(p && q) by simp [state]] at u v
  rw [plan,List.map_append,List.map_map,List.map_map,Action.result,complete]
  change (localPlan false s.length).map (localSample m n k s p q) ++
    (localPlan true s.length).map (localSample m n (k+1) s p q)=_
  simp only [localPlan,Bool.false_eq_true,if_false,if_true,List.map_cons,u,v,localSample,f,g,h]

variable {i j : Nat}

private theorem room (bound : Array.depth s≤m) (lt : i<(plan m n k s.length).length) :
    i<(Action.result (p::q::s) (Array.Source.circuit s.length)).length := by
  rw [←trace m n k s p q bound,List.length_map]
  exact lt

theorem observation (bound : Array.depth s≤m) (lt : i<(plan m n k s.length).length) :
    sample (input m n s p q) (plan m n k s.length)[i]=
      (Action.result (p::q::s) (Array.Source.circuit s.length))[i]'(room m n k s p q bound lt) := by
  have a := trace m n k s p q bound
  have h := congrArg (fun xs => xs[i]?) a
  dsimp only at h
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,
    List.getElem?_eq_getElem (room m n k s p q bound lt)] at h
  exact Option.some.inj h

theorem generated (bound : Array.depth s≤m) (lt : i<(plan m n k s.length).length) :
    let t := Array.Source.high s p q i
    let a := sample (input m n s p q) (plan m n k s.length)[i]
    Fifo.phase t=Exact.phaseOf a ∧
    ∃ ys, line ForwardLoom.Bobbin.source (Array.Source.tape s p q) t=true::ys ∧
      line ForwardLoom.Bobbin.source (Array.Source.tape s p q) (t+1)=ys++Exact.mark a := by
  rw [observation _ _ _ _ _ _ bound lt]
  exact Exact.generated _ _ _ _ (room m n k s p q bound lt)

theorem chronological (bound : Array.depth s≤m) (lt : i<j)
    (le : j<(plan m n k s.length).length) :
    Array.Source.high s p q i<Array.Source.high s p q j ∧
    ((plan m n k s.length)[i]'(by omega)).1<(plan m n k s.length)[j].1 :=
  ⟨Exact.increasing _ _ _ _ _ lt (room m n k s p q bound le),
    List.pairwise_iff_getElem.mp (ordered m n k s bound) _ _ (by omega) le lt⟩

theorem precedes (bound : Array.depth s≤m) (lt : k+1<n) {r : Point}
    (mem : r∈plan m n k s.length) (t : Nat)
    (alarm : detector.fires (run (input m n s p q) t)) : r.1<t :=
  Nat.lt_of_lt_of_le (earlier m n k s bound lt mem)
    ((stationary m n s p q bound t).mp alarm).1

end Rule30.Quad.Command.BobbinStation.Bank.Fold.Source
