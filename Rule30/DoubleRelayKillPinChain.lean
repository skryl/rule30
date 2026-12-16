import Rule30.DoubleRelayKillPinDrain

/-!
The last payload bit actually controls the raw contact in the
next pass. Reversing that bit changes the contact, the next
packet, and the same four-sample alarm as reversing the contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime returnTime)
open PeriodTest.Pulse (Packets complete)
set_option Elab.async false

def late (s : Supply) (b : Bool) (k : Nat) :=
  run (seed s b) (writeTime (final s k))
def switched (s : Supply) (b : Bool) (k : Nat) :=
  splice (seed s b) (writeTime (final s k))

variable (s : Supply) (b : Bool) (k : Nat)

theorem outgoing (l : k=0 ∨ b=true) :
    answer s b (final s k)=pending (!b) := by
  have u : Renew.spin drain (pick b) k=some (pick b) := by
    cases k with
    | zero => rfl
    | succ k =>
      have g : b=true := l.resolve_left (by omega)
      rw [g,spin];rfl
  rw [answer,final,marker,atTime _ _ _ _ _ (by unfold turns resume;omega),
    u,←Fresh.begin s k,emitting]
  cases b <;> rfl

theorem route :
    command s drain (final s k) (pending (!b))=act b := by
  have l : resume s.later+3+5<turns s.later := by unfold resume turns;omega
  rw [command,final,marker,(clock _ _ _ l).1,(clock _ _ _ l).2,
    instruction,if_pos (by rw [count];unfold turns resume;omega),←Fresh.begin s k,emitting]
  cases b <;> rfl

theorem staged (l : k=0 ∨ b=true) :
    Flow.Gate (command s drain) (final s k) (late s b k) (pending (!b)) := by
  rw [←outgoing s b k l]
  exact written _ _ _ _

theorem chain (l : k=0 ∨ b=true) :
    let x := late s b k
    x (-301)=(!b) ∧ run x 6562 (-303)=b ∧ run x 6564 (-301)=b ∧
      run (flip x) 6562 (-303)=(!b) ∧ run (flip x) 6564 (-301)=(!b) := by
  have h := staged s b k l
  have a := h.raw
  have u := (raw h).2
  have v := (raw h.switch).2
  have r := route s (!b) k
  rw [route] at u
  rw [r] at v
  have c (j : Bool) : Serial.symbol (pending (!j))=(!j) ∧ decide (act j=2)=j :=
    by cases j <;> decide
  rw [(c b).1] at a
  rw [(c b).2] at u
  rw [(c (!b)).2] at v
  exact ⟨a,(gate h (route s b k)).1,u,(gate h.switch r).1,v⟩

theorem diverted (l : k=0 ∨ b=true) :
    Flow.Path (command s drain) (finished s k) (run (flip (late s b k)) 6566)
      (fun j => answer s (!b) (finished s k+j)) := by
  have h := (staged s b k l).switch.next
  rw [together,route] at h
  apply Flow.Gate.path
  · rw [Nat.add_zero,selected]
    exact h
  exact fun i => recurrence _ _ _ _

theorem returned (l : k=0 ∨ b=true) (i : Nat) :
    let n := finished s k+i
    Pent.read (switched s b k (returnTime n))=answer s (!b) n := by
  have h := diverted s b k l i
  dsimp only
  rw [switched,splice,if_neg (by have := together s k;unfold returnTime writeTime;omega),
    show returnTime (finished s k+i)-writeTime (final s k)=6566+(6566*i+5903) by
      have := together s k;unfold returnTime writeTime;omega,
    run_add,run_add _ (6566*i)]
  exact h.arrival.2.readout

def redirected (s : Supply) (b : Bool) (k i : Nat) :=
  if i<final s k then answer s b i else
  if i=final s k then pending b else answer s (!b) i

theorem upstream (l : k=0 ∨ b=true) :
    Packets (fun t => switched s b k t (-535)) (redirected s b k) := by
  intro i
  rw [redirected]
  dsimp only
  by_cases d : i<final s k
  · rw [if_pos d]
    obtain ⟨p,r,x,v,g⟩ := packets s drain (pick b) i
    refine ⟨p,r,x,v,?_⟩
    intro t lo hi
    rw [switched,splice,if_pos (by unfold writeTime;omega)]
    exact g _ lo hi
  rw [if_neg d]
  by_cases e : i=final s k
  · rw [if_pos e,e]
    have h := (staged s b k l).switch
    rw [Bool.not_not] at h
    refine ⟨Flow.script (command s drain),final s k+1,_,h,?_⟩
    intro t lo hi
    rw [switched,splice,if_neg (by unfold writeTime;omega),
      show 6566*final s k+t-writeTime (final s k)=t-663 by unfold writeTime;omega]
    rfl
  rw [if_neg e]
  have a := diverted s b k l (i-finished s k)
  have u := together s k
  dsimp only at a
  rw [Nat.add_sub_of_le (by omega)] at a
  refine ⟨Flow.script (command s drain),i+1,_,a,?_⟩
  intro t lo hi
  rw [switched,splice,if_neg (by unfold writeTime;omega),
    show 6566*i+t-writeTime (final s k)=6566+(6566*(i-finished s k)+(t-663)) by
      unfold writeTime;omega,run_add,run_add _ (6566*(i-finished s k))]
  rfl

theorem sameAlarm (l : k=0 ∨ b=true) (t : Nat) :
    complete (fun u => switched s b k u (-535)) t ↔
      complete (column (seed s b) (finished s k)) t := by
  rw [(upstream s b k l).view.complete,changedReport]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  have a := together s k
  unfold redirected
  by_cases d : i<final s k
  · rw [if_pos d,if_pos (by omega),answer_zero,and_comm]
  rw [if_neg d]
  by_cases e : i=final s k
  · rw [if_pos e,if_pos (by omega)]
    have g : turns s.later≤final s k → b=true := by
      intro h
      rcases l with rfl|rfl
      · simp [finished,index] at a;omega
      rfl
    cases b <;> simp [pending] at * <;> omega
  rw [if_neg e,if_neg (by omega),answer_zero,and_comm]
  simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
