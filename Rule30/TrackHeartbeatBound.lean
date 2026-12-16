import Rule30.TrackHeartbeatTransfer

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Two effectively chosen later starts with periodic traces
give a terminating finite detector on every input. The onset and
period bounds can even depend on the selected start. -/

variable {x : Row} {a p t : Nat → Nat} {i b : Int} {test : Row → Bool}

theorem bounded (m : ∀n,n≤a n) (h : ∀n,0<p n) (g : ∀n,Beat (frame x (a n)) i (p n) (t n))
    (e : Uses test b) (A : Nat) :
    scan test (frame x A) (bound a i b A p t)=true ↔ Occurs test (frame x A) := by
  let l := low i b A
  let r := high a i b A
  have hl : A+(b-i).toNat≤a l := m _
  have hr : a l+1≤a r := m _
  have left : site i A (a l)<site i A (a r) := by unfold site;omega
  have right : b≤site i A (a r) := by unfold site;omega
  let T := max (a l+t l) (a r+t r)-A
  have u : Beat (frame x A) (site i A (a l)) (p l*p r) T :=
    transfer ((g l).times (p r)) (by unfold T;omega)
  have v : Beat (frame x A) (site i A (a r)) (p l*p r) T := by
    rw [Nat.mul_comm]
    exact transfer ((g r).times (p l)) (by unfold T;omega)
  exact finite (e.more right) left (Nat.mul_pos (h l) (h r)) u v

def breakAt (i : Int) (p : Nat) (y : Row) := run y p i != y i

theorem checks (i : Int) (p : Nat) : Uses (breakAt i p) i := by
  intro y z g
  have q : y i=z i := g 0 i (by omega)
  rw [breakAt,breakAt,g p i (by omega),q]

theorem broken (i : Int) (p : Nat) (x : Row) :
    Occurs (breakAt i p) x ↔ ¬Beat x i p 0 := by
  simp [Occurs,breakAt,Beat,run_add]

def pattern (s : Int) (w : List Bool) (x : Row) :=
  List.ofFn (fun j : Fin w.length => x (s+↑j.val)) == w

theorem patternUses (s : Int) (w : List Bool) : Uses (pattern s w) (s+↑w.length) := by
  intro y z h
  have v : (fun j : Fin w.length => y (s+↑j.val)) =
           (fun j : Fin w.length => z (s+↑j.val)) := by
    funext j
    exact h 0 (s+↑j.val) (by omega)
  rw [pattern,pattern,v]

end Rule30.TrackHeartbeat
