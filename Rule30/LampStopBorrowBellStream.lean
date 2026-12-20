import Rule30.LampStopBorrowBellList
import Rule30.HiddenTileBirchFeed

/-!
No endpoint is needed. The infinite installation is defined site by
site by finite truncation. An arbitrary feed can require a nonperiodic
western exterior. The finite encodings with fixed periodic exteriors
are covered separately in LampStopBorrowBellList.
-/
namespace Rule30.LampStop.Borrow.Bell

abbrev Source := Nat → Entry

def build (f : Source) (n : Nat) : Nat → Row
  | 0 => encode []
  | m+1 => prepare (f n).1 (f n).2 (build f (n+1) m)

private theorem localize {x y : Row} (p : Entry) (i : Int)
    (h : ∀k,i+28≤k → k≤0 → x k=y k) :
    prepare p.1 p.2 x i=prepare p.1 p.2 y i := by
  rw [prepare,prepare]
  split
  · exact HiddenTile.Birch.sameUnder _ _ _ _ (by omega) (fun k l u => h k (by omega) (by omega))
  rfl

theorem agree (f : Source) (n r s : Nat) (i : Int)
    (l : i≤0) (a : 0<i+28*↑r) (b : 0<i+28*↑s) :
    build f n r i=build f n s i := by
  induction r generalizing s n i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [build,build]
      exact localize (f n) _ (fun k h e => ih _ _ _ e (by omega) (by omega))

def stream (f : Source) (n : Nat) : Row :=
  fun i => build f n ((-i).toNat/28+1) i

variable {f : Source} {n : Nat} {x : Row}

theorem stage (h : Fits x (stream f n)) :
    Fits x (prepare (f n).1 (f n).2 (stream f (n+1))) := by
  intro i l
  rw [h i l,stream,build]
  exact localize (f n) _ (fun k g e => agree _ _ _ _ _ e (by omega) (by omega))

theorem at_record (h : Fits x (stream f n)) (k : Nat) :
    Fits (run x (28*k)) (stream f (n+k)) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact restart (stage ih)

theorem read (h : Fits x (stream f n)) (k : Nat) :
    let p := f (n+k)
    run x (28*k) 0=p.1 ∧ run x (28*k) (-3)=p.2 ∧
    triple (run x (28*k+1))=(!p.2,p.2,p.1) ∧
    run x (28*k+2) (-2)=(!active p) := by
  rw [run_add,run_add x (28*k) 2]
  have q := block (stage (at_record h k))
  exact ⟨q.first,q.second,q.early.1,q.early.2.1⟩

theorem scan (h : Fits x (stream f n)) (t : Nat) :
    detector.fires (run x t) ↔ t%28=2 ∧ active (f (n+t/28))=true := by
  have p := stage (at_record h (t/28))
  have q : stream f (n+t/28+1) (-1)=false := rfl
  have a := report p q (t%28) (Nat.mod_lt _ (by decide))
  rw [←run_add,Nat.div_add_mod] at a
  exact a

theorem alarms (f : Source) :
    detector.eventually (stream f 0) ↔ ∃k, active (f k)=true := by
  have h : Fits (stream f 0) (stream f 0) := fun _ _ => rfl
  constructor
  · rintro ⟨t,q⟩
    exact ⟨_,((scan h t).mp q).2⟩
  rintro ⟨k,u⟩
  refine ⟨28*k+2,(scan h _).mpr ⟨by omega,?_⟩⟩
  rwa [show 0+(28*k+2)/28=k by omega]

end Rule30.LampStop.Borrow.Bell
