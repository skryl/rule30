import Rule30.LampStopBorrowToggleFinite

/-!
Match finite installations with the infinite supply in their exact cones.
The last twelve ticks need extra care for the 28-cell read detector.
Its seven central cells rule out a match even where the full window
can see the changed exterior.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace Closed
open HiddenTile.Restart (Past Bar)

variable {f : Program} {x y : Row} {s : Bool} {m t : Nat} {i j : Int}

theorem suffix (d : Deck) (n m : Nat) (l : -23-24*↑m≤i) (u : i< -23) :
    strip d n m i=stock d n i := by
  induction m generalizing i n with
  | zero => omega
  | succ m ih =>
    rw [strip,ready d n i (by omega),prepare,prepare]
    apply localize
    intro k b _
    rw [face,face]
    split
    · exact ih _ (by omega) (by omega)
    rfl

def extend (x : Row) (f : Program) (s : Bool) : Row :=
  fun i => if i≤0 then board f s i else x i

theorem fits (x : Row) (f : Program) (s : Bool) : Fits (extend x f s) (board f s) :=
  fun _ l => if_pos l

theorem agree (h : Fits x (seed f s m)) (l : -23-96*↑m+↑t≤i) :
    run x t i=run (extend x f s) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,extend]
    split
    · rename_i a
      rw [h _ a,seed,board,face,face]
      split
      · exact suffix _ _ _ (by omega) (by omega)
      rfl
    rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i:=i-1) (by omega),ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem register (h : Fits x (seed f s m)) (k : Nat) (u : k≤m) :
    run x (96*k) (-19)=value f s k := by
  rw [agree h (by omega),Toggle.register (fits x f s)]

theorem watch (h : Fits x (seed f s m)) (t : Nat) :
    Watch.detector.fires (run x t) ↔
      t<96*m ∧ t%96=24 ∧ value f s (t/96)=true ∧ f (t/96)=true := by
  by_cases l : t<96*m
  · rw [and_iff_right l,←Watch.exact_time (fits x f s)]
    apply forall_congr'
    intro j
    have z : j.val<7 := j.isLt
    have a := agree (i:=Watch.detector.start+j.val) (t:=t) h
      (by change -23-96*↑m+↑t≤(-19:Int)+↑j.val;omega)
    exact iff_of_eq (congrArg (fun u => u=Watch.detector.pattern.get j) a)
  have a := silentWatch h (t-96*m)
  rw [Nat.add_sub_of_le (by omega : 96*m≤t)] at a
  simp [l,a]

theorem early (h : Fits x (seed f s m)) (u : t+13≤96*m) :
    Probe.detector.fires (run x t) ↔ Probe.detector.fires (run (extend x f s) t) := by
  rw [Probe.fires,Probe.fires]
  apply forall_congr'
  intro j
  rw [agree h (by omega)]

theorem last (h : Fits x (seed f s m)) (u : t<96*m) (v : 96*m<t+13) :
    ¬Probe.detector.fires (run x t) := by
  intro e
  have z := Probe.center e
  have a : Probe.Center (run (extend x f s) t) := by
    intro j
    rw [←agree h (by omega)]
    exact z j
  have := Probe.center_time (fits x f s) t a
  omega

theorem probe (h : Fits x (seed f s m)) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k,k+1<m ∧ t=96*(k+1) ∧ value f s k=true ∧ f k=true ∧ f (k+1)=true := by
  by_cases l : t+13≤96*m
  · rw [early h l,Probe.match_time (fits x f s)]
    exact ⟨fun ⟨k,r,a⟩ => ⟨k,by omega,r,a⟩,fun ⟨k,_,a⟩ => ⟨k,a⟩⟩
  have q : ¬Probe.detector.fires (run x t) := by
    by_cases u : t<96*m
    · exact last h u (by omega)
    have a := silentProbe h (t-96*m)
    rwa [Nat.add_sub_of_le (by omega : 96*m≤t)] at a
  exact ⟨fun e => (q e).elim,fun ⟨k,b,r,_⟩ => by omega⟩

end Closed
end Rule30.LampStop.Borrow.Toggle
