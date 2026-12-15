import Rule30.WatchHeadCanalFrontierCost

/-! Trace the first discrepancy backward across an interval of
agreement. This uses only the observed later row on that interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Ruler (frame)
open Watched.Control (Pair push)

structure Wake (x : Row) (b : Int) (t s D : Nat) : Prop where
  same : ∀ d, cut s≤d → d<D → read x b t d=ref s d
  different : read x b t D≠ref s D

variable {x : Row} {b : Int} {t s D : Nat}

theorem Wake.scanAt (h : Wake x b (t+1) s D) (k : Nat) (e : cut s+k≤D) :
    pair x b t (cut s+k)=scan (pair x b t (cut s)) ((493*s+cut s)%533) k ∧
    model s (cut s+k)=scan (model s (cut s)) ((493*s+cut s)%533) k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    rw [←Nat.add_assoc,reverse,before,u,v,scan,scan,letter,h.same _ (by omega) (by omega)]
    exact ⟨rfl,rfl⟩

theorem Wake.back (h : Wake x b (t+1) s D) (e : cut (s+1)≤D) :
    Wake x b t (s+1) D := by
  have start : pair x b t (cut (s+1))=model s (cut (s+1)) := by
    obtain ⟨u,v⟩ := h.scanAt (cost s) e
    rw [cut,u,v]
    exact resets.eq (reset s) _ _
  have every : ∀ d, cut (s+1)≤d → d≤D → pair x b t d=model s d := by
    intro d l
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro q
      rw [←Nat.add_assoc,reverse,h.same _ (by rw [cut];omega) (by omega),
        ih (by omega),before]
  constructor
  · intro d l u
    rw [←output,←origin,every _ (by omega) (by omega)]
  rw [←output,←origin,reverse,before,every _ e (by omega)]
  exact opposite _ _ _ h.different

theorem backwards (s : Nat) (q : Rightmost (frame x (t+s)) x (b-↑D))
    (h : Lower x b 0) (e : cut s≤D) : Wake x b t s D := by
  induction s generalizing t with
  | zero =>
    rw [Nat.add_zero] at q
    constructor
    · intro d _ l
      rw [read,q.2 (b-↑d) (by omega),h,ref,Nat.mul_zero,Nat.zero_add]
    rw [read,ref,Nat.mul_zero,Nat.zero_add,←h]
    exact q.1
  | succ s ih =>
    apply Wake.back _ e
    rw [show t+(s+1)=t+1+s by omega] at q
    exact ih q (by rw [cut] at e;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
