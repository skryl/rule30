import Rule30.WatchStaggerDecoder

/-!
Changing the early marker to zero postpones that decrement.
Within six crossings the word settles into a second closed orbit.
At every subsequent visit it has the same low digit as before.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

private def layer (u : Bool) (n : Nat) : List Nat :=
  match u,n with
  | false,0 => [0x7c80073756,0x480073756]
  | false,1 => [0x209cd56b5e,0x709cd56b5e,0x509cd56b5e]
  | false,2 => [0x2ad86729e]
  | false,3 => [0x50f5e64d5e]
  | false,4 => [0x6795b6729e]
  | false,5 => [0x20d1e64d5e]
  | true,0 => [0x1b397c353e,0x33397c353e]
  | true,1 => [0x5209c0b29e,0x2209c0b29e,0x7209c0b29e]
  | true,2 => [0x5d28a64d5e,0x7d28a64d5e,0x6d28a64d5e]
  | true,3 => [0x1f95b6729e]
  | true,4 => [0x20d1e64d5e]
  | true,5 => [0x42c3b6729e]
  | _,_ => [alternate (phase u n)]

private theorem final_layer (u : Bool) {n : Nat} (h : 6≤n) :
    layer u n=[alternate (phase u n)] := by
  obtain ⟨j,rfl⟩ : ∃j,n=j+6 := ⟨n-6,by omega⟩
  cases u <;> rfl

private def good (u : Bool) (n : Nat) :=
  ∀ w∈layer u n,
    Banks.check 51
      (fun z => safe 4 z && (layer u (n+1)).contains (go 4 z%2^39)) (plan (commands 6))
      [block w]=true

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 13000 in
private theorem table : ∀ u : Bool, ∀ i : Fin 7, good u i.val := by
  unfold good
  decide

private theorem all_rows (u : Bool) (n : Nat) : good u n := by
  by_cases h : n<7
  · exact table u ⟨n,h⟩
  have j := table (phase u n) ⟨6,by decide⟩
  change good (phase u n) 6 at j
  have a : phase (phase u n) 6=phase u n := by simp [phase]
  have b : phase (phase u n) 7=phase u (n+1) := by
    rw [phase_next u n]
    unfold phase
    cases u <;> cases decide (n%2=1) <;> decide
  rw [good,final_layer _ (by decide),final_layer _ (by decide),a,b] at j
  rw [good,final_layer _ (by omega),final_layer _ (by omega)]
  exact j

variable {x : Nat} {u v : Bool}

private theorem step {n : Nat} (h : x%2^39∈layer u n) :
    safe 10 (block x)=true ∧ move x%2^39∈layer u (n+1) := by
  have f : block x%2^51∈[block (x%2^39)] := by
    rw [List.mem_singleton]
    unfold block
    omega
  obtain ⟨t,k⟩ := certified _ (by decide) f (all_rows u n _ h)
  rw [permitted] at t
  have j := initial (go 6 (block x)) (39+(plan (commands 4)).length)
  rw [time] at j
  obtain ⟨z,l⟩ := Replay.transfer (n:=39) (commands 4) j
  change Match (go 4 (go 6 (block x))) (go 4 (go 6 (block x)%2^51)) 39 at l
  rw [(combined 6 4 _).1,t,Bool.true_and,move,(combined 6 4 _).2,l.clip]
  rw [Bool.and_eq_true] at k
  exact ⟨z.trans k.1,by simpa [go] using k.2⟩

def switch (x : Nat) := x ^^^ 1

private theorem initial_switch (h : Word x true u v) : switch x%2^39∈layer u 0 := by
  have b : Match (switch x) (switch (pattern true u v)) 39 := by
    intro j hj
    rw [switch,switch,Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=43) h j (by omega)]
  rw [b.clip]
  cases u <;> cases v <;> decide

private theorem run_switch (h : Word x true u v) (r k : Nat) :
    let y := switch x
    safe (10*r) (pack (k+r) y)=true ∧
    go (10*r) (pack (k+r) y)=pack k (after y r) ∧
    after y r%2^39∈layer u r := by
  induction r generalizing k with
  | zero => exact ⟨rfl,rfl,initial_switch h⟩
  | succ r ih =>
    obtain ⟨t,w,p⟩ := ih (k+1)
    obtain ⟨b,c⟩ := step p
    obtain ⟨e,f⟩ := through b k
    dsimp only
    rw [show k+(r+1)=k+1+r by omega,Nat.mul_succ,(combined _ _ _).1,
      (combined _ _ _).2,t,w,combine k 1,Bool.true_and,Quarter.after_add]
    exact ⟨e,f,c⟩

theorem Word.reroute (h : Word x true u v) {r : Nat} (n : 6≤r) :
    safe (10*r) (pack r (switch x))=true ∧
    go (10*r) (pack r (switch x))=after (switch x) r ∧
    Other (after (switch x) r) (Quarter.first u r) := by
  obtain ⟨t,w,p⟩ := run_switch h r 0
  rw [Nat.zero_add] at t w
  rw [final_layer _ n,List.mem_singleton] at p
  have e : phase u r=Quarter.first u r := by
    apply Bool.eq_iff_iff.mpr
    cases u <;> simp [phase,Quarter.first] <;> omega
  rw [e] at p
  exact ⟨t,w,p⟩

end Rule30.Watched.Control.Twelve.Stagger
