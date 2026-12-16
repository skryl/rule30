import Rule30.CollisionCutoffCone

/-! At every edited arrival the normal trit reaches the guard bank
again. Extending the unread bank in a proof row establishes when
a delayed marker would have reached the detector without its cutoff. -/
namespace Rule30.Collision.Cutoff.Lace
open Packet Ruler Weighted
open Chain (Pair)
open Address (blank)
set_option maxRecDepth 5000

private theorem extend {x : Row} {j : Int} {m : Nat} (h : Chain.Tape x j (guards m)) (k : Nat) :
    ∃y,Chain.Tape y j (guards (m+k)) ∧ ∀i,atEnd j m≤i → y i=x i := by
  induction m generalizing x j with
  | zero =>
    let z := Route.load j (guards (0+k)) [] 1
    let y := fun i => if i<j then z i else x i
    have a : Chain.Tape z j (guards (0+k)) := (Route.prepare _ _ [] 1).1
    refine ⟨y,?_,fun i l => if_neg (by unfold atEnd at l;omega)⟩
    have b := a.shift 0 (y:=y) (by intro i r;rw [Int.add_zero];exact if_pos r)
    rwa [Int.add_zero] at b
  | succ m ih =>
    rw [guards,List.replicate_succ,Chain.Tape] at h
    obtain ⟨y,u,v⟩ := ih h.2
    refine ⟨y,?_,?_⟩
    · rw [show m+1+k=m+k+1 by omega,guards,List.replicate_succ,Chain.Tape]
      refine ⟨?_,u⟩
      intro i r
      rw [v _ (by unfold atEnd;omega),h.1 _ r]
    intro i l
    exact v _ (by unfold atEnd at *;omega)

theorem stage (w : Feed) :
    exitAt w=12+60*↑(Index.guards (total w)+count (fed w):Nat) ∧
    atEnd (exitAt w) (Index.guards (total w))=port (total w)+↑(delay w) := by
  have z := space w
  have d := (dt w).1
  unfold port due at *
  unfold exitAt atEnd
  omega

theorem ahead (w : Feed) (s : Nat) (l : delay w+s≤due (total w)) :
    alarm (live w (delay w+s)) 12 ↔ delay w+s=due (total w) ∧ count (fed w)=0 := by
  obtain ⟨h,g⟩ := arrives w
  let m := Index.guards (total w)
  let k := count (fed w)
  have a : exitAt w-60*↑(m+k:Nat)=12 := by
    rw [(stage w).1]
    unfold m k
    omega
  obtain ⟨y,t,r⟩ := extend h k
  have b : alarm y (exitAt w) := by
    intro i q
    rw [r _ (by unfold atEnd;omega)]
    exact g _ q
  have e : m+k≤(guards (Index.guards (total w)+k)).length := by simp [guards,m]
  obtain ⟨_,f⟩ := Address.transit t (quiet _) b (m+k) e
  rw [a] at f
  have z (i : Nat) : live w (delay w+s) (12+↑i)=run y s (12+↑i) := by
    rw [upper _ _ _ (by unfold port;omega),shadow,after]
    apply light_cone
    intro u o _
    apply Eq.symm
    apply r
    rw [(stage w).2]
    unfold port
    omega
  have d := (dt w).1
  have dur : delay w=total w+60*k := d
  have lim : due (total w)=total w+96*m := rfl
  constructor
  · intro q
    have hit : alarm (run y s) 12 := fun i p => (q i p).trans (z _)
    have no : ¬s<96*(m+k) := fun p => f.2 _ p hit
    change delay w+s=due (total w) ∧ k=0
    omega
  rintro ⟨r1,r2⟩ i r3
  have eq : 96*(m+k)=s := by change k=0 at r2;omega
  rw [eq] at f
  exact (f.1 i r3).trans (z i).symm

theorem whileReading (w : Feed) (t : Nat) (e : t<delay w) :
    ¬detector.fires (live w t) := by
  intro bad
  have a : detector.fires (run (input (initial w)) t) := by
    rw [fires] at bad ⊢
    intro i l
    rw [←unchanged _ _ _ (by omega) (by omega)]
    exact bad i l
  have z := ((exact (initial w) _).mp a).1
  have h := (dt w).2.1
  unfold total base at h
  unfold ring at z
  omega

end Rule30.Collision.Cutoff.Lace
