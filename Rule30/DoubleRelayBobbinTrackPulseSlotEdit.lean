import Rule30.DoubleRelayBobbinTrackPulseSlotReset

/-! Diagnostics can change a single generated bit independently
at any subset of operations. With no diagnostics this is run. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
set_option Elab.async false

abbrev Edits := Nat → Option Bool

def change (w : Stock) (f : Edits) (t : Nat) :=
  if t%500=451 ∧ (w (t/500)).isSome then f (t/500) else none

def set (o : Option Bool) (x : Row) :=
  match o with
  | none => x
  | some a => Plan.write x a

def trace (w : Stock) (x : Row) (f : Edits) : Nat → Row
  | 0 => x
  | t+1 => set (change w f (t+1)) (step (trace w x f t))

theorem ordinary (w : Stock) (x : Row) : trace w x (fun _ => none)=run x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [trace,ih,run]; simp [change,set]

theorem atGate (w : Stock) (f : Edits) (t : Nat) (a : Bool)
    (h : change w f t=some a) :
    ∃i,(plan w).ask i=true ∧ t=i+2 := by
  unfold change at h
  split at h
  · rename_i e
    cases g : w (t/500) with
    | none => rw [g] at e; simp at e
    | some q =>
      exact ⟨_,issue g (u:=39) (Or.inr (Or.inr (Or.inl rfl))),
        by have := e.1;unfold start;omega⟩
  contradiction

theorem away (w : Stock) (x : Row) (f : Edits) (t : Nat) (i : Int) (e : i≠3) :
    trace w x f (t+1) i=step (trace w x f t) i := by
  rw [trace]
  cases change w f (t+1) with
  | none => rfl
  | some b => exact if_neg e

theorem follows (w : Stock) (x : Row) (f : Edits) :
    (plan w).Follows (trace w x f) := by
  refine ⟨fun t i e => away w x f t i (by omega),?_⟩
  intro t g i _
  rw [trace]
  cases e : change w f (t+1) with
  | none => rfl
  | some b => exact False.elim (g (Or.inr (atGate _ _ _ _ e)))

variable {w : Stock} {x : Row} {n i : Nat} {q : Pair}

theorem freshAt (g : (plan w).Installed x) (f : Edits) (n : Nat) :
    Packet.Has (trace w x f (start n)) 1 90 seed := by
  apply fresh
  refine ⟨by unfold start;omega,?_⟩
  intro s l h
  have b : 500*n+5≤s := by unfold start at *;omega
  have e : (s+1)%500≠451 := by unfold start at *;omega
  refine ⟨((follows w x f).actual g s).center.trans (quiet w n b h),?_⟩
  rw [trace,change,if_neg (fun m => e m.1),set]

theorem inside (g : w n=some q) (f : Edits) (l : i<89) :
    change w f (start n+i+1)=(if i=40 then f n else none) := by
  rw [change,show (start n+i+1)/500=n by unfold start;omega,g,
    show (start n+i+1)%500=410+i+1 by unfold start;omega]
  simp [show (410+i+1=451)=(i=40) by apply propext;omega]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
