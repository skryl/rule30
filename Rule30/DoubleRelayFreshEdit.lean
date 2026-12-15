import Rule30.DoubleRelayFreshRead

/-!
A choice of either stored digit and any amount of older data
already read, including zero. All cases change only site −301.
The simultaneous companion digit at −304 is unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (writeTime seenTime)

def point (s : Supply) (k : Nat) (b : Bool) : Nat → Nat
  | 0 => index s (4*k) (if b then 5 else 2)
  | p+1 => cross s (4*k) p (if b then 3 else 2)
def date (s : Supply) (k p : Nat) (b : Bool) := writeTime (point s k b p)
def before (s : Supply) (k p : Nat) (b : Bool) := run (input s both) (date s k p b)
def edited (s : Supply) (k p : Nat) (b : Bool) (t : Nat) :=
  splice (input s both) (date s k p b) t
def branch (s : Supply) (k p : Nat) (b : Bool) (n : Nat) :=
  if n<point s k b p then both else removed b

variable {s : Supply} {p : Nat}

theorem byPin (z : Bits) (k : Nat) (b : Bool) (u : p≤s.later.length) :
    result s z (point s k b p)=pack (if b then swap z else z) := by
  cases p with
  | zero => rw [point,atFront _ _ _ _ (by cases b <;> decide),seeded];cases b <;> rfl
  | succ p =>
    rw [point,atCross _ _ _ _ _ (by omega) (by cases b <;> decide),seeded]
    cases b <;> rfl

theorem exchangeable (k : Nat) (b : Bool) (u : p≤s.later.length) :
    result s both (point s k b p)=pending true ∧
      result s (removed b) (point s k b p)=pending false := by
  rw [byPin _ k b u,byPin _ k b u]
  cases b <;> exact ⟨rfl,rfl⟩

theorem active (k : Nat) (b : Bool) (u : p≤s.later.length) :
    Gate s (point s k b p) (before s k p b) (pending true) := by
  rw [←(exchangeable k b u).1];exact written _ _ _

theorem independent (k : Nat) (b : Bool) (u : p≤s.later.length) :
    let x := before s k p b
    (∀ j,flip x j≠x j ↔ j= -301) ∧ pins x=(true,true) ∧
      pins (flip x)=(false,true) ∧ run x 5903 7=true ∧ run (flip x) 5903 7=false := by
  have g := active k b u
  exact ⟨one _,twoPins (z:=(true,true)) g,twoPins (z:=(false,true)) g.switch,
    g.arrival.2.now 9 (by decide),g.switch.arrival.2.now 9 (by decide)⟩

theorem moved (k : Nat) (b : Bool) (u : p≤s.later.length) :
    let n := point s k b p
    Flow.Path (command s) n (flip (before s k p b)) (fun i => result s (removed b) (n+i)) := by
  dsimp only
  apply Flow.Gate.path
  · rw [Nat.add_zero,(exchangeable k b u).2]
    exact (active k b u).switch
  exact fun i => recurrence s (removed b) _

theorem unchanged (k : Nat) (b : Bool) (u : p≤s.later.length) (i : Nat) (j : Int) (l : j< -2) :
    let x := before s k p b
    run x (6566*i+5903) j=run (flip x) (6566*i+5903) j := by
  have h : Flow.Path (command s) (point s k b p) (before s k p b)
      (fun i => result s both (point s k b p+i)) := by
    apply Flow.Gate.path
    · exact written _ _ _
    exact fun i => recurrence s both _
  exact h.shared (moved k b u) i j l

theorem back (k : Nat) (b : Bool) (u : p≤s.later.length) (n : Nat) :
    Gate s n (edited s k p b (writeTime n)) (result s (branch s k p b n) n) := by
  rw [edited,splice,branch]
  by_cases h : n<point s k b p
  · rw [if_pos (by unfold date writeTime;omega),if_pos h]
    exact written s both n
  rw [if_neg (by unfold date writeTime;omega),if_neg h]
  have v := moved k b u (n-point s k b p)
  dsimp only at v
  rw [Nat.add_sub_of_le (by omega)] at v
  rw [show writeTime n-date s k p b=6566*(n-point s k b p) by unfold date writeTime;omega]
  exact v

theorem eventsAfter (k : Nat) (b : Bool) (u : p≤s.later.length) (q : State) (t : Nat) :
    (alarm q).fires (edited s k p b t) ↔
      ∃ n,t=seenTime n ∧ result s (branch s k p b n) n=q := by
  rw [edited,splice]
  split
  · rename_i h
    rw [events]
    unfold date writeTime at h
    unfold branch seenTime
    constructor
    · rintro ⟨n,e,v⟩
      exact ⟨n,e,by rwa [if_pos (by omega)]⟩
    rintro ⟨n,e,v⟩
    rw [if_pos (by omega)] at v
    exact ⟨n,e,v⟩
  rename_i h
  change (alarm q).fires (run (flip (before s k p b)) _) ↔ _
  rw [(moved k b u).events]
  unfold date writeTime at *
  unfold branch seenTime
  constructor
  · rintro ⟨i,e,v⟩
    exact ⟨point s k b p+i,by omega,by rwa [if_neg (by omega)]⟩
  rintro ⟨n,e,v⟩
  have g : point s k b p≤n := by omega
  rw [if_neg (by omega)] at v
  exact ⟨n-point s k b p,by omega,by rwa [Nat.add_sub_of_le g]⟩

theorem readAfter (k : Nat) (b : Bool) (u : p≤s.later.length) (j : Nat) (l : j<s.later.length) :
    let x := edited s k p b
    (x (writeTime (cross s (4*k) j 0)) (-301) ^^ x (writeTime (cross s (4*k) j 1)) (-301))=
      bit (old s (4*k)) j := by
  have e : branch s k p b (cross s (4*k) j 1)=branch s k p b (cross s (4*k) j 0) := by
    cases p <;> cases b <;>
      simp only [branch,point,cross,index,Bool.false_eq_true,if_true,if_false] <;>
      split <;> split <;> first | rfl | omega
  dsimp only
  rw [(back k b u _).raw,(back k b u _).raw,e,atCross _ _ _ _ _ l (by decide),
    atCross _ _ _ _ _ l (by decide)]
  simp [crossing,high,invert]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
