import Rule30.BobbinLogicTailMirrorRace

/-! When the two dates differ, all remaining timer digits are
absorbed into the growing sector after only one more sweep.
The original memory remains recoverable as an initial segment. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
set_option Elab.async false

def disarmed (z : State) := z.write=4 ∧ Over (Safe 4) z.ones

theorem suppressR (k : Nat) :
    disarmed (send 0 (signalL++(timer (3*k+2) (trigger signalR)).map lift)) := by
  have a := safeTimer (3*k+1) (trigger signalR)
  rw [send.append,show send 0 signalL=⟨4,[]⟩ by rfl]
  change disarmed (pre [] (send 4 _))
  rw [pre.nil,steady a]
  exact ⟨rfl,closed (.inr rfl) a⟩

theorem suppressL (k : Nat) :
    disarmed (send 0 (timer (3*k+2) (trigger signalL)++signalR)) := by
  rw [send.append,timer,raised]
  have e : send 0 signalR=⟨4,[1,1,1,1,2,4,4,0,4,4,4,0]⟩ := by rfl
  change disarmed (pre _ (send 0 signalR))
  rw [e]
  refine ⟨rfl,Over.join (safeTimer (3*k) (trigger signalL)) ?_⟩
  exact (show ∀i : Digit,i∈[1,1,1,1,2,4,4,0,4,4,4,0] → Safe 4 i by decide)

variable {w : Tape} (h : Over West w)
include h

theorem safeMemory (n : Nat) : Over (Safe 0) (memory n w) := by
  intro i g
  obtain ⟨d,z,k⟩ := List.mem_flatMap.mp g
  rcases List.mem_append.mp k with k|k
  · obtain rfl := (List.mem_replicate.mp k).2;decide
  obtain rfl := List.mem_singleton.mp k
  exact (show ∀i,West i → Safe 0 i by decide) _ (h _ z)

/-- Every generated digit has a unique surviving descendant. -/
theorem interrupted (n : Nat) (v : Tape) (g : disarmed (send 0 v)) :
    ∃u,turn ⟨0,memory n w++v⟩=⟨4,(send 0 (memory n w)).ones++u⟩ ∧
      Over (Safe 4) ((send 0 (memory n w)).ones++u) ∧
      turn (send 0 (memory n w))=⟨0,memory n w⟩ := by
  refine ⟨(send 0 v).ones,?_,?_,spin (safeMemory h n)⟩
  · rw [turn,send.append,steady (safeMemory h n)]
    change pre _ (send 0 v)=_
    rw [pre,g.1]
  rw [steady (safeMemory h n)]
  apply Over.join _ g.2
  intro d a
  exact ⟨(closed (.inl rfl) (safeMemory h n) d a).1,.inl rfl⟩

theorem survives (e : w≠[]) (n : Nat) (v : Tape) (g : disarmed (send 0 v)) :
    ¬drains ⟨0,memory n w++v⟩ := by
  obtain ⟨u,l,a,b⟩ := interrupted h n v g
  rw [Depth.drop _ 1]
  change ¬drains (turn ⟨0,memory n w++v⟩)
  rw [l]
  apply live (.inr rfl) a
  intro t
  have z := (List.append_eq_nil_iff.mp t).1
  rw [turn,z,send.nil] at b
  have p := (advance (payload h) n).2.2.1
  have r : memory n w=[] := congrArg State.ones b.symm
  rw [r] at p
  exact e p.symm

theorem unequal (e : w≠[]) (n m : Nat) (d : n≠m) : ¬drains (start w n m) := by
  rcases Nat.lt_or_gt_of_ne d with a|a
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [show n+1+k=n+k+1 by omega,Depth.drop _ (3*(n+1)),earlier h]
    exact survives h e _ _ (suppressR k)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [show m+1+k=m+k+1 by omega,Depth.drop _ (3*(m+1)),later h]
  exact survives h e _ _ (suppressL k)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
