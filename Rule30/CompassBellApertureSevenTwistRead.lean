import Rule30.CompassBellApertureSevenTwistStart

namespace Rule30.Watched.Control.Seven.Edge.Twist

def sample (b : Bool) := if b then 94 else 65
def duration (r : Nat) := 70*r+14
def startTime (cs : List Command) := complete cs+duration (rest cs.length)

theorem prefixCheck (b : Bool) :
    sliceCheck 1 (7*beginPhase b+14) 7 (sample b)=true := by cases b <;> decide +kernel

theorem sampleAt {x : Nat} (b : Bool) (h : Onward x) (r : Nat) :
    let s := row (train r (half b x))
    (∀ i<duration r,¬alarm.fires (run s i)) ∧ Prefix (run s (duration r)) 7 (sample b) := by
  have a := transport r (phaseGap b h).1
  rw [train_step] at a
  have v : Rotor.Loaded (row (train (r+1) x)) (r+1) := ⟨x,h,fun _ _ => rfl⟩
  have p : 7*beginPhase b+14≤70 := by cases b <;> decide
  have z := v.first
  rw [Nat.add_comm r 1] at v
  have w := (v.carry (n:=r)).slice
    (fun i l => by rw [Nat.add_comm 1 r];exact z.2 i (by omega)) (prefixCheck b)
  rw [Nat.add_comm 1 r,show 70*r+(7*beginPhase b+14)=7*beginPhase b+duration r by unfold duration;omega,
    run_add,a.eq] at w
  refine ⟨?_,w⟩
  intro i l
  rw [←a.eq,←run_add]
  exact z.2 _ (by unfold duration at *;omega)

theorem Front.sampleAt {s : Row} {r : Nat} {b : Bool} (h : Front s r b) :
    (∀ i<duration r,¬alarm.fires (run s i)) ∧ Prefix (run s (duration r)) 7 (sample b) := by
  obtain ⟨x,u,v⟩ := h (duration r+7)
  obtain ⟨a,w⟩ := Twist.sampleAt b u r
  constructor
  · intro i e
    have z := a i e
    rw [Watched.alarm_iff] at z ⊢
    rw [cone v _ 0 (by omega),cone v _ 1 (by omega)]
    exact z
  intro i l
  rw [cone v _ _ (by omega),w i l]

theorem read (cs : List Command) :
    (∀ i<startTime cs,¬alarm.fires (run (stream cs) i)) ∧
    Prefix (run (stream cs) (startTime cs)) 7 (sample (final cs false)) := by
  obtain ⟨_,_,q,h⟩ := startup cs
  obtain ⟨a,w⟩ := h.sampleAt
  rw [startTime,run_add]
  refine ⟨?_,w⟩
  intro i l
  by_cases p : i<complete cs
  · exact q i p
  rw [show i=complete cs+(i-complete cs) by omega,run_add]
  exact a _ (by omega)

def pulses : Command → List Bool
  | (false,false) => [true,true,true,false,true,false]
  | (false,true) => [true,false,true,false,false,false]
  | (true,false) => [true,true,false,true,false,false]
  | (true,true) => [true,true,true,true,true,false]
def reader (g : Command) := FeedRail.rewind (pulses g) terminal
def controller (m : Nat) (g : Command) := delayRail (reader g) 0 (56+280*m+duration (rest m))
def initial (cs : List Command) (g : Command) := paste (controller cs.length g) (stream cs)

theorem sizeOfPulses (g : Command) : (pulses g).length=6 := by
  rcases g with ⟨p,q⟩
  cases p <;> cases q <;> rfl

theorem readerCheck (g : Command) (b : Bool) :
    Octo.trace (next g b) (pulses g) 7 (sample b)=true := by
  rcases g with ⟨p,q⟩
  cases p <;> cases q <;> cases b <;> decide +kernel

theorem output {s : Row} {b : Bool} (g : Command) (u : Prefix s 7 (sample b)) :
    Result (paste (reader g) s) (next g b) 6 := by
  have m : Match (capture s 64) (sample b) 7 := by
    intro i l
    rw [captured _ _ _ (by omega),u _ l]
  obtain ⟨a,v⟩ := Octo.traceSound m (readerCheck g b)
  have z := travelBits terminal a
  rw [sizeOfPulses] at z
  exact finishAt (by decide) ⟨_,v,z⟩

theorem answer (cs : List Command) (g : Command) :
    Result (initial cs g) (next g (final cs false)) (startTime cs+6) := by
  obtain ⟨q,h⟩ := read cs
  have a := prelude (reader g) (d:=0) (startup cs).1 q
  have w := output g h
  rw [Result] at w ⊢
  split
  · rename_i z;rw [if_pos z] at w;exact a.completes w
  rename_i z;rw [if_neg z] at w
  exact fun u => w (a.eventual.mp u)

end Rule30.Watched.Control.Seven.Edge.Twist
