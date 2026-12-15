import Rule30.TwoReachPoolCount

/-!
A sharp order-of-growth obstruction for lists of complete successful
histories. A single three-label table needs quadratically many distinct
witnesses as the horizon grows. This does not constrain encodings that
combine multiple successful histories in a single test.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Path history valid)
open Ray (Table State)

private theorem points {h x y : Nat} (u : (x,y) ∈ triangle h) : x+y≤h := by
  induction h with
  | zero => simp [triangle] at u;omega
  | succ h ih =>
    rw [triangle,List.mem_append,List.mem_map] at u
    rcases u with ⟨n,l,e⟩|v
    · rw [List.mem_range] at l
      simp at e
      omega
    exact Nat.le_succ_of_le (ih v)

theorem triangle_distinct (h : Nat) : (triangle h).Nodup := by
  induction h with
  | zero => simp [triangle]
  | succ h ih =>
    rw [triangle,List.Nodup,List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun i j n e => n (congrArg Prod.fst e))
      List.nodup_range,ih,?_⟩
    rintro a u b v rfl
    obtain ⟨n,l,rfl⟩ := List.mem_map.mp u
    have e := points v
    omega

/-- Drain X, then Y, then stay halted. -/
def drain : Table 2 := fun q =>
  if q=0 then .decX 0 1 else if q=1 then .decY 1 2 else .halt

def counts : Path 2 → Nat × Nat
  | [] => (0,0)
  | (.decX,_)::w => ((counts w).1+1,(counts w).2)
  | (.decY,_)::w => ((counts w).1,(counts w).2+1)
  | _::w => counts w

private def recordsAt (s : State 2) (h x y : Nat) :=
  counts (history drain s h)=(x,y) ∧ stopped drain (iterateSource (step drain) s h)

private theorem waiting (h : Nat) : recordsAt ⟨2,0,0⟩ h 0 0 := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih => exact ih

private theorem second (y h : Nat) : recordsAt ⟨1,0,y⟩ (y+1+h) 0 y := by
  induction y with
  | zero => rw [show 0+1+h=h+1 by omega];exact waiting h
  | succ y ih =>
    rw [show y.succ+1+h=y+1+h+1 by omega]
    refine ⟨?_,ih.2⟩
    change ((counts (history drain ⟨1,0,y⟩ (y+1+h))).1,
      (counts (history drain ⟨1,0,y⟩ (y+1+h))).2+1)=(0,y+1)
    rw [ih.1]

private theorem both (x y h : Nat) : recordsAt ⟨0,x,y⟩ (x+y+2+h) x y := by
  induction x with
  | zero => rw [show 0+y+2+h=y+1+h+1 by omega];exact second y h
  | succ x ih =>
    rw [show x.succ+y+2+h=x+y+2+h+1 by omega]
    refine ⟨?_,ih.2⟩
    change ((counts (history drain ⟨0,x,y⟩ (x+y+2+h))).1+1,
      (counts (history drain ⟨0,x,y⟩ (x+y+2+h))).2)=(x+1,y)
    rw [ih.1]

theorem drain_trace {x y h : Nat} (l : x+y≤h) :
    counts (history drain ⟨0,x,y⟩ (h+2))=(x,y) ∧
    stopped drain (iterateSource (step drain) ⟨0,x,y⟩ (h+2)) := by
  have e := both x y (h-(x+y))
  rw [show x+y+2+(h-(x+y))=h+2 by omega] at e
  exact e

/-- Even keeping only accepting histories cannot give a linear-sized
verifier of this form. At H=h+2 at least H(H−1)/2 clauses are needed. -/
theorem lower (ws : List (Path 2)) (h : Nat)
    (complete : ∀ x y, stopped drain (iterateSource (step drain) ⟨0,x,y⟩ (h+2)) →
      ∃ w∈ws, w.length=h+2 ∧ valid drain ⟨0,x,y⟩ w=true) :
    (h+1)*(h+2)/2≤ws.length := by
  rw [← area,← List.length_map (f:=counts) (as:=ws)]
  apply length_le (triangle_distinct h)
  rintro ⟨x,y⟩ e
  obtain ⟨c,g⟩ := drain_trace (points e)
  obtain ⟨w,u,l,f⟩ := complete x y g
  have v := ((Paths.accepts drain ⟨0,x,y⟩ ((Paths.member _ _).mpr l)).mp f).1
  exact List.mem_map.mpr ⟨w,u,by rw [v,c]⟩

theorem pool_lower (h : Nat) :
    (h+1)*(h+2)/2≤(pool (m:=2) 0 (h+2)).length := by
  apply lower
  intro x y g
  let s : State 2 := ⟨0,x,y⟩
  exact ⟨_,member_history drain s (h+2),Paths.history_length drain s (h+2),
    (Paths.accepts drain s ((Paths.member _ _).mpr
      (Paths.history_length drain s (h+2)))).mpr ⟨rfl,g⟩⟩

end Rule30.Two.Reach.Pool
