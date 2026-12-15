import Rule30.ForwardLoomPairSignal

/-! The distinct question of ordinary empty-tape halting for the
same program. A nonempty cycle is one possible source outcome. -/
namespace Rule30.ForwardLoom.PairRead.Empty
open CTS

def stops (p : Phase) (w : Word) := Halts next halted (cfg p w)

theorem blank (p : Phase) : stops p [] := ⟨0,rfl⟩

theorem pop (p : Phase) (b : Bool) (w : Word) :
    stops p (b::w) ↔ stops (p+1) (w++goal.emit p b) := by
  have step : next (cfg p (b::w))=cfg (p+1) (w++goal.emit p b) := by
    cases b <;> simp [cfg,next,Plan.Target.emit] <;> first | rfl | exact ⟨rfl,rfl⟩
  rw [stops,stops,Halts,Halts,←step]
  constructor
  · rintro ⟨_|k,h⟩
    · cases h
    exact ⟨k,h⟩
  rintro ⟨k,h⟩
  exact ⟨k+1,h⟩

theorem pass (p : Phase) (w z : Word) :
    stops p (w++z) ↔ stops (phase p w) (z++expand (writes p w)) := by
  induction w generalizing p z with
  | nil =>
    have h : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    simp [writes,h,expand]
  | cons b w ih =>
    rw [List.cons_append,pop,List.append_assoc,ih,move,output,writes]
    simp [expand,List.append_assoc]

theorem first (p : Phase) (w : Word) :
    stops p w ↔ stops (phase p w) (expand (writes p w)) := by
  simpa using pass p w []

theorem live (n : Nat) : ¬stops 2 (copies unit (n+1)) := by
  rintro ⟨t,h⟩
  change halted (iterateSource next (cycle n) t) at h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => cases h
    | 1 => cases h
    | 2 => cases h
    | 3 => cases h
    | k+4 =>
      have g : halted (iterateSource next (iterateSource next (cycle n) 4) k) := by
        simpa only [show k+4=4+k by omega,Nat.succ_add,Nat.zero_add,iterateSource] using h
      rw [returnCycle] at g
      exact ih _ (by omega) g

end Rule30.ForwardLoom.PairRead.Empty
