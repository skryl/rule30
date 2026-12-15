import Rule30.DoubleRelayAlternateRead

/-!
One flip at the generated selector reverses the alternation forever.
A different one-cell test at the end of a long word removes the
last high and exhausts the queue on the following instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

def edited (d : Data) (b : Bool) (k t : Nat) := splice (input d b) (date d k) t
def boundary (d : Data) (k : Nat) := k*turns d+(span d+2)
def endRow (d : Data) (b : Bool) (k : Nat) := run (input d b) (writeTime (boundary d k))
def cut (d : Data) (b : Bool) (k t : Nat) := splice (input d b) (writeTime (boundary d k)) t
def remaining (i : Nat) : State := if i=0 then 1 else 0

theorem replacement (d : Data) (g : Good d) (b : Bool) (k : Nat) :
    Track d (k*turns d) (flip (fresh d b k)) (!(swap b k)) :=
  continueFrom g (generated d g b k).switch

theorem unchanged (d : Data) (g : Good d) (b : Bool) (k n : Nat) (j : Int) (l : j< -2) :
    run (fresh d b k) (6566*n+5903) j=run (flip (fresh d b k)) (6566*n+5903) j :=
  (continueFrom g (generated d g b k)).shared (replacement d g b k) n j l

theorem changedEvents (d : Data) (g : Good d) (b : Bool) (i : Nat) (s : Nat → State)
    (h : Flow.Path (step d) i (flip (run (input d b) (writeTime i))) s) (q : State) (t : Nat) :
    (alarm q).fires (splice (input d b) (writeTime i) t) ↔
      (∃ n<i,t=seenTime n ∧ result d b n=q) ∨ ∃ n,t=seenTime (i+n) ∧ s n=q := by
  rw [splice]
  split
  · rename_i u
    rw [events d g]
    unfold writeTime at u
    unfold seenTime
    constructor
    · rintro ⟨n,e,v⟩
      exact .inl ⟨n,by omega,e,v⟩
    rintro (⟨n,_,e,v⟩|⟨n,e,v⟩)
    · exact ⟨n,e,v⟩
    omega
  rw [h.events]
  unfold writeTime at *
  unfold seenTime
  constructor
  · rintro ⟨n,e,v⟩
    exact .inr ⟨n,by omega,v⟩
  rintro (⟨n,_,e,v⟩|⟨n,e,v⟩)
  · omega
  exact ⟨n,by omega,v⟩

theorem editEvents (d : Data) (g : Good d) (b : Bool) (k : Nat) (q : State) (t : Nat) :
    (alarm q).fires (edited d b k t) ↔
      (∃ n<k*turns d,t=seenTime n ∧ result d b n=q) ∨
      ∃ n,t=seenTime (k*turns d+n) ∧ result d (!(swap b k)) n=q :=
  changedEvents d g b _ _ (replacement d g b k) q t

theorem editQuiet (d : Data) (g : Good d) (b : Bool) (k t : Nat) :
    ¬emptyAlarm.fires (edited d b k t) := by
  rw [emptyAlarm,editEvents d g]
  rintro (⟨n,_,_,v⟩|⟨n,_,v⟩)
  · exact (alive _ _ _).1 v
  exact (alive _ _ _).1 v

theorem reverse (d : Data) (g : Good d) (b : Bool) (k n : Nat) :
    let i := k*turns d
    let x := fresh d b k
    let t := 6566*(n*turns d)
    (∀ j, flip x j≠x j ↔ j= -301) ∧
      run x t (-301)≠run (flip x) t (-301) ∧
      Gate d (i+n*turns d) (run (flip x) t) (pending (!(swap (swap b k) n))) := by
  have h := continueFrom g (generated d g b k) (n*turns d)
  have e := replacement d g b k (n*turns d)
  have v (c : Bool) : swap (!c) n=(!(swap c n)) := by unfold swap;split <;> rfl
  rw [(selected _ _ _).1] at h
  rw [(selected _ _ _).1,v] at e
  exact ⟨one _,by
    rw [h.raw,e.raw]
    cases swap (swap b k) n <;> decide,e⟩

theorem terminal (d : Data) (g : Good d) (b : Bool) (k : Nat) (l : swap b k=true) :
    Gate d (boundary d k) (endRow d b k) (pending true) ∧
    queue d b (boundary d k)=[true] := by
  obtain ⟨e,v⟩ := segment d b k (span d+2) (by unfold turns;omega)
  rw [l,last] at e
  rw [l,endWord] at v
  exact ⟨by
    have h := written d g b (boundary d k)
    rw [boundary,e] at h
    exact h,v⟩

theorem release (d : Data) (k : Nat) : step d (boundary d k) 1=0 := by
  rw [step,boundary,again,atPhase,Nat.mod_eq_of_lt (by unfold turns;omega),command,
    if_neg (by omega),if_pos rfl]
  rfl

theorem stopped (d : Data) (g : Good d) (b : Bool) (k : Nat) (l : swap b k=true) :
    Flow.Path (step d) (boundary d k) (flip (endRow d b k)) remaining := by
  apply Flow.Gate.path (show Gate d _ _ (remaining 0) from (terminal d g b k l).1.switch)
  intro n
  cases n with
  | zero => exact release d k
  | succ n => exact zero _ _

theorem cutStops (d : Data) (g : Good d) (b : Bool) (k : Nat) (l : swap b k=true) (t : Nat) :
    emptyAlarm.fires (cut d b k t) ↔ ∃ n, t=seenTime ((k+1)*turns d+n) := by
  rw [cut,emptyAlarm,changedEvents d g b _ _ (stopped d g b k l)]
  have h : (k+1)*turns d=boundary d k+1 := by rw [Nat.succ_mul];unfold boundary turns;omega
  rw [h]
  constructor
  · rintro (⟨n,_,_,v⟩|⟨n,e,v⟩)
    · exact absurd v (alive _ _ _).1
    cases n with
    | zero => exact absurd v (by decide)
    | succ n => exact ⟨n,by rwa [show boundary d k+1+n=boundary d k+(n+1) by omega]⟩
  rintro ⟨n,e⟩
  exact .inr ⟨n+1,by rwa [show boundary d k+(n+1)=boundary d k+1+n by omega],rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
