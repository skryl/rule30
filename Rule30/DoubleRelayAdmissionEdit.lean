import Rule30.DoubleRelayAdmissionRead

/-!
At a crossing with both choices set, the two restored pins accept
independent one-cell reversals. These occur after both samples
of the older digit. All later turns retain the same commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
open Serial (writeTime seenTime returnTime symbol)

def both : Bits := (true,true)
def removed (b : Bool) : Bits := if b then (true,false) else (false,true)
def point (d : Word) (k j : Nat) (b : Bool) :=
  cross d (4*k) j (if b then 3 else 2)
def date (d : Word) (k j : Nat) (b : Bool) := writeTime (point d k j b)
def before (d : Word) (k j : Nat) (b : Bool) := run (input d both) (date d k j b)
def edited (d : Word) (k j : Nat) (b : Bool) (t : Nat) :=
  splice (input d both) (date d k j b) t
def branch (d : Word) (k j : Nat) (b : Bool) (n : Nat) :=
  if n<point d k j b then both else removed b

variable {d : Word} {j : Nat}

theorem exchangeable (k : Nat) (b : Bool) (l : j<d.length) :
    result d both (point d k j b)=pending true ∧
      result d (removed b) (point d k j b)=pending false := by
  rw [point,cross,atCross _ _ _ _ _ l (by cases b <;> decide),
    atCross _ _ _ _ _ l (by cases b <;> decide),seeded,seeded]
  cases b <;> exact ⟨rfl,rfl⟩

theorem active (k : Nat) (b : Bool) (l : j<d.length) :
    Gate d (point d k j b) (before d k j b) (pending true) := by
  rw [←(exchangeable k b l).1];exact written _ _ _

theorem pin (k : Nat) (b : Bool) (l : j<d.length) :
    let x := before d k j b
    (∀ i,flip x i≠x i ↔ i= -301) ∧
      x (-301)=true ∧ flip x (-301)=false ∧
      run x 5903 7=true ∧ run (flip x) 5903 7=false := by
  have h := active k b l
  exact ⟨one _,h.raw,h.switch.raw,h.arrival.2.now 9 (by decide),
    h.switch.arrival.2.now 9 (by decide)⟩

theorem moved (k : Nat) (b : Bool) (l : j<d.length) :
    let n := point d k j b
    Flow.Path (command d) n (flip (before d k j b)) (fun i => result d (removed b) (n+i)) := by
  dsimp only
  apply Flow.Gate.path
  · rw [Nat.add_zero,(exchangeable k b l).2]
    exact (active k b l).switch
  exact fun i => recurrence d (removed b) _

theorem unchanged (k : Nat) (b : Bool) (l : j<d.length) (i : Nat) (p : Int) (v : p< -2) :
    let x := before d k j b
    run x (6566*i+5903) p=run (flip x) (6566*i+5903) p := by
  have h : Flow.Path (command d) (point d k j b) (before d k j b)
      (fun i => result d both (point d k j b+i)) := by
    apply Flow.Gate.path
    · exact written _ _ _
    exact fun i => recurrence d both _
  exact h.shared (moved k b l) i p v

theorem back (k : Nat) (b : Bool) (l : j<d.length) (n : Nat) :
    Gate d n (edited d k j b (writeTime n)) (result d (branch d k j b n) n) := by
  rw [edited,splice,branch]
  by_cases u : n<point d k j b
  · rw [if_pos (by unfold date writeTime;omega),if_pos u]
    exact written d both n
  rw [if_neg (by unfold date writeTime;omega),if_neg u]
  have v := moved k b l (n-point d k j b)
  dsimp only at v
  rw [Nat.add_sub_of_le (by omega)] at v
  rw [show writeTime n-date d k j b=6566*(n-point d k j b) by unfold date writeTime;omega]
  exact v

theorem eventsAfter (k : Nat) (b : Bool) (l : j<d.length) (q : State) (t : Nat) :
    (alarm q).fires (edited d k j b t) ↔
      ∃ n,t=seenTime n ∧ result d (branch d k j b n) n=q := by
  rw [edited,splice]
  split
  · rename_i u
    rw [events]
    unfold date writeTime at u
    unfold branch seenTime
    constructor
    · rintro ⟨n,e,v⟩
      exact ⟨n,e,by rwa [if_pos (by omega)]⟩
    rintro ⟨n,e,v⟩
    rw [if_pos (by omega)] at v
    exact ⟨n,e,v⟩
  rename_i u
  change (alarm q).fires (run (flip (before d k j b)) _) ↔ _
  rw [(moved k b l).events]
  unfold date writeTime at *
  unfold branch seenTime
  constructor
  · rintro ⟨i,e,v⟩
    exact ⟨point d k j b+i,by omega,by rwa [if_neg (by omega)]⟩
  rintro ⟨n,e,v⟩
  have g : point d k j b≤n := by omega
  rw [if_neg (by omega)] at v
  exact ⟨n-point d k j b,by omega,by rwa [Nat.add_sub_of_le g]⟩

theorem held (k : Nat) (b : Bool) (l : j<d.length) (i : Nat) (u : i<d.length) :
    let x := edited d k j b
    (x (writeTime (cross d (4*k) i 0)) (-301) ^^ x (writeTime (cross d (4*k) i 1)) (-301))=
      bit (old d (4*k)) i := by
  have e : branch d k j b (cross d (4*k) i 1)=branch d k j b (cross d (4*k) i 0) := by
    simp only [branch,point,cross,index,entry]
    cases b <;> simp only [Bool.false_eq_true,if_true,if_false] <;> split <;> split <;> first | rfl | omega
  dsimp only
  rw [(back k b l _).raw,(back k b l _).raw,e]
  have v := (crossed d (branch d k j b (cross d (4*k) i 0)) (4*k) i u).2.2.2.2
  rw [older,(read _ _ _).1,(read _ _ _).1] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
