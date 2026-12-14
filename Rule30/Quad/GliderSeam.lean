import Rule30.Quad.GliderHops

/-!
The 255-ray command field and the target field are separate records.
The target stays in its own periodic spelling through tick 197. The
bound holds in both launch modes and for both command values. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

def visible (v : Nat) := (v &&& 1) + (if (v &&& 3)=0 then 0 else 2)

private def route : Bool → Hops
  | false => [(3,2),(4,2),(6,3),(6,3),(6,3),(3,3),(5,3),(3,3),(3,3),(4,3),(4,3),(4,3),
     (6,2),(3,3),(4,3),(6,2),(5,3),(4,3),(3,3),(6,3),(4,3),(4,3),(4,3),(3,3),
     (3,3),(6,2),(4,3),(4,3),(4,3),(3,3),(5,3),(5,3),(6,3),(5,3),(6,3),(6,3),
     (6,2),(5,3),(6,3),(5,3),(4,3),(4,3),(3,3),(4,3)]
  | true => [(3,2),(4,2),(6,3),(3,3),(6,3),(4,3),(4,3),(5,3),(3,3),(4,3),(3,3),(6,2),
     (3,3),(6,2),(4,3),(4,3),(5,3),(3,3),(5,3),(3,3),(3,3),(6,2),(6,2),(3,3),
     (6,3),(4,3),(6,3),(4,3),(4,3),(4,3),(3,3),(4,3),(4,3),(4,3),(4,3),(3,3),
     (6,2),(5,3),(4,3),(6,2),(3,3),(6,2),(5,3),(4,3),(6,3)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem seamChecked (p : Bool) :
    ticks (route p)=197 ∧
    traverse visible 10 (if p then 772 else 468) 33 278
      (join 1 255 (command p) token) (route p)=true := by
  decide +revert +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem cycle (p d : Bool) (i : Fin 46) :
    agree (size d) (stage p d i.val) (stage false d i.val)=true ∧
    agree 255 (stage p d i.val >>> size d) (stage p false i.val >>> size false)=true := by
  decide +revert +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem checkAdvance (d : Bool) (i : Fin 46) (v : Fin 4) :
    visible v.val=visible (sync (33+i.val)) →
    agree (size d) (update 1 (join 1 (size d) (stage false d i.val) v.val))
      (stage false d (i.val+1))=true := by
  decide +revert +kernel

variable {q p d : Bool} {j : Int} {r : Nat} {x : Row}

/-- At any prepared phase the lower record depends only on d,
and the upper record only on p. -/
theorem independent (h : Has x j (span d) (stage p d r)) :
    Has x j (size d) (stage false d r) ∧
    Has x (j+size d) 255 (stage p false r >>> size false) := by
  obtain ⟨a,b⟩ := cycle p d ⟨r%46,Nat.mod_lt _ (by decide)⟩
  simp only [stage,Nat.mod_mod] at a b
  refine ⟨h.replace (by unfold span;omega) a,?_⟩
  have s : Has x (j+size d) 255 (stage p d r >>> size d) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h _ (by unfold span;omega)]
    congr 1;omega
  exact s.replace (Nat.le_refl _) b

private theorem stepTarget (h : Has x j (size d) (stage false d r))
    (v : Fin 4) (k : Has x (j+size d) 2 v.val)
    (eq : visible v.val=visible (sync (33+r))) :
    Has (frame x 1) j (size d) (stage false d (r+1)) := by
  apply (after (h.append k) 1 (m:=size d) (by omega)).replace (Nat.le_refl _)
  have a := checkAdvance d ⟨r%46,Nat.mod_lt _ (by decide)⟩ v
  rw [sync_eq (r:=33+r%46) (u:=33+r) (by rw [Nat.add_mod_mod])] at a
  simpa only [evolve,stage,Nat.mod_mod,Nat.mod_add_mod] using a eq

theorem untouched (h : Has x j (span d) (stage p d 0)) (k : Port x (j+span d) q)
    (t : Nat) (ht : t≤197) : Has (frame x t) j (size d) (stage false d t) := by
  cases q with
  | false => exact (independent (still h k t)).1
  | true =>
    have c : Has x (j+size d+255) 23 token := by
      rw [show j+size d+255=j+span d by unfold span;omega]
      exact k
    have s := (traversed ((fields h).2.append c) (seamChecked p).2).1
    rw [(seamChecked p).1] at s
    induction t with
    | zero =>
      rw [origin]
      exact (independent h).1
    | succ t ih =>
      obtain ⟨v,u,e⟩ := s t (by omega)
      rw [add]
      exact stepTarget (ih (by omega)) v u e

end Rule30.Quad.Glider.Transfer
