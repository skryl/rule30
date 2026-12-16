import Rule30.WatchHeadCanalMeterThirteenCycleResult

/-! An alternative occupancy display also handles both
successive diagnostic substitutions. At commands 4–6 this
one combines two literals in one occupancy test per row.
The ordinary display and the physical alarm are unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Start Data)
open Compass.Pulse (Word)

def alternate (f : Fin 19 → Bool) (k : Nat) : Word :=
  match k with
  | 4 => slot (!f 11) (!f 5) ++ [f 5] ++ slot (!f 5 || !f 11) (!f 5)
  | 5 => slot (f 4) (f 8) ++ slot (f 12) (f 1) ++ slot (!f 4 || !f 8) (!f 8)
  | 6 => slot (!f 5) (!f 13) ++ [!f 5] ++ slot (f 5) (f 13) ++ slot (f 5 && !f 13) (f 0)
  | 7 => slot (f 14) (f 6) ++ [!f 6]
  | _ => read f k

def inspect (y : Nat → Row) (k : Nat) : Word :=
  if k<8 then alternate (fun i => y k (1+↑i.val)) k else readAt y k

variable {x : Row} {p : Data} {k : Nat}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
theorem secondary (p : Data) : ∀i : Fin 8,∀z∈Two.frame i.val p,
    alternate (fun j => z.testBit j.val) i.val=(current p i.val).tape := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> decide +kernel

theorem reassigned (a : Start x p) (q r : Data) (l : Covers r k) :
    inspect (Two.path x q r) k=(current (if k=0 then p else if k=1 then q else r) k).tape := by
  by_cases h : k<8
  · rw [inspect,if_pos h]
    have g : Two.At (Two.path x q r k) k (if k=0 then p else if k=1 then q else r) := by
      split
      · subst k
        exact ⟨a.1,_,(Two.startCheck p).1,a.2⟩
      split
      · subst k;exact a.first q
      exact a.flow q r (by omega) (by have := Two.length r;omega)
    obtain ⟨_,z,e,b⟩ := g
    have f : (fun j : Fin 19 => Two.path x q r k (1+↑j.val))=
        fun j => z.testBit j.val := by
      funext i;exact (b i.val i.isLt).symm
    rw [f]
    exact secondary _ ⟨_,h⟩ z e
  rw [inspect,if_neg h,if_neg (by omega : ¬k=0),if_neg (by omega : ¬k=1)]
  exact (assigned a q r).2 _ (by omega) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
