import Rule30.QuickRelay

/-!
Single-site comparisons between processor phases. Rejoin phase
four after d ticks. When the changed site lies sufficiently far
right it cannot disturb the clock or create intervening labels.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay
open Return (Safe start half)

def later (x p : Nat) : Nat → Nat
  | 0 => x
  | j+1 => Watched.tick (clock (4+(p+j))) (later x p j)

def update (x p k : Nat) (v : Bool) (d : Nat) :=
  later (set (half x p) k v) p d

def adjust (z : Row) (p k : Nat) (v : Bool) (d : Nat) :=
  run (putAt (run z p) (1+↑k) v) d

variable {z w : Row} {x p k d n : Nat} {v : Bool}

theorem protects (z : Row) (p k : Nat) (v : Bool) :
    Same (putAt (run z p) (1+↑k) v) (run z p) k :=
  fun _ hi => if_neg (by omega)

theorem adjust_same (z : Row) (p k : Nat) (v : Bool) (l : d+n≤k) :
    Same (adjust z p k v d) (run z (p+d)) n := by
  rw [run_add]
  exact (protects z p k v).flow l

theorem phase (h : Safe x) (k p : Nat) (v : Bool) (l : d≤k) :
    adjust (start x) p k v d=state (4+(p+d)) (update x p k v d) := by
  induction d with
  | zero =>
    rw [adjust,run,drive h,update,later]
    funext i
    rw [putAt,state,state,set_bit]
    by_cases a : i≤0
    · rw [if_neg (by omega),if_pos a,if_pos a];rfl
    rw [if_neg a,if_neg a]
    split <;> split <;> first | rfl | omega
  | succ d ih =>
    have e := ih (by omega)
    have a : adjust (start x) p k v (d+1)=step (adjust (start x) p k v d) := rfl
    rw [a,e,one,update,update,later,show 4+(p+(d+1))=4+(p+d)+1 by omega]
    intro g
    have r := adjust_same (start x) p k v (by omega : d+1≤k) 1 (by decide)
    rw [e,edge,safe_edge h _ g] at r
    exact r

theorem align (h : Safe x) (v : Bool) (l : d≤k) (e : (p+d)%8=0) :
    adjust (start x) p k v d=start (update x p k v d) := by
  rw [phase h k p v l,start]
  funext i
  simp only [state,wall,show (4+(p+d))%8=4%8 by omega]

theorem Prefix.shift (h : Prefix z x n) (r : Safe x) (u : 7≤n) (v : Bool)
    (l : d≤k) (e : (p+d)%8=0) (g : p+d≤n) :
    Prefix (adjust z p k v d) (update x p k v d) (n-(p+d)) := by
  obtain ⟨y,rfl,q⟩ := h
  have h₁ := q.safe u r
  have h₂ := ((q.flow (by omega : p+(n-p)≤n)).change (1+↑k) v).flow
    (by omega : d+(n-(p+d))≤n-p)
  change Same (adjust (start y) p k v d) (adjust (start x) p k v d) _ at h₂
  rw [align h₁ v l e,align r v l e] at h₂
  rw [align h₁ v l e]
  exact ⟨_,rfl,h₂⟩

theorem Same.no_token (r : Same z w n) (a : 8≤n) (h : ¬(token v).fires w) :
    ¬(token v).fires z := by
  intro p
  apply h
  intro i
  have u : i.val<15 := i.isLt
  rw [←r ((token v).start+↑i.val) (by change -6+↑i.val≤(↑n:Int);omega)]
  exact p i

end Rule30.Quick.Dispatch.Feed.Relay
