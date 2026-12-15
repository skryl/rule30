import Rule30.DoubleRelaySerialGate

/-!
Each whole word emerges one symbol per return. A fixed pair of
stationary detectors recognizes each symbol at all times. Queue
exhaustion has its own detector and needs no index or timer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial

def Track (d : Data) (i : Nat) (x : Row) (b : Bool) :=
  ∀ n, Gate d (i+n) (run x (6566*n)) (result d b n)

def reports (c : Bool) (x : Row) :=
  ∃ q : State, q≠0 ∧ symbol q=c ∧ (alarm q).fires x

variable {d : Data} {i k : Nat} {x y : Row} {b c : Bool}

theorem again (d : Data) (k n : Nat) :
    atPhase d (k*turns d+n)=atPhase d n := by
  rw [atPhase,atPhase,Nat.add_comm,Nat.add_mul_mod_self_right]

theorem Gate.track (h : Gate d (k*turns d) x (pending b)) : Track d (k*turns d) x b := by
  intro n
  induction n with
  | zero => rw [(initial _ _).1];exact h
  | succ n ih =>
    have g := ih.next
    rw [step,again,←step,(advance d b n).1,←run_add] at g
    rw [Nat.mul_succ]
    exact g

theorem track (d : Data) (b : Bool) : Track d 0 (run (input d b) 663) b := by
  have h := loaded d b
  rw [←Nat.zero_mul (turns d)] at h
  have e := h.track
  rwa [Nat.zero_mul] at e

theorem Track.flash (h : Track d i x b) (n : Nat) :
    Flash.Seen 10 (run x (6566*n+455)) (result d b n) := by
  rw [run_add]
  exact (h n).seen

theorem Track.events (h : Track d i x b) (q : State) (t : Nat) :
    (alarm q).fires (run x t) ↔ ∃ n, t=6566*n+455 ∧ result d b n=q := by
  constructor
  · intro f
    let n := (t+3924)/6566
    exact ⟨n,((h.flash n).window (by unfold n;omega) (by unfold n;omega)).mp f⟩
  rintro ⟨n,rfl,e⟩
  exact (h.flash n).read.mpr e

theorem Track.none (h : Track d i x b) (t : Nat) :
    emptyAlarm.fires (run x t) ↔ b=false ∧ ∃ n, t=6566*(short d+n)+455 := by
  rw [emptyAlarm,h.events]
  constructor
  · rintro ⟨n,t,e⟩
    obtain ⟨v,l⟩ := (exhausted _ _ _).mp e
    exact ⟨v,n-short d,by omega⟩
  rintro ⟨v,n,e⟩
  exact ⟨short d+n,e,(exhausted _ _ _).mpr ⟨v,by omega⟩⟩

theorem Track.report (h : Track d i x b) (c : Bool) (t : Nat) :
    reports c (run x t) ↔ ∃ n, t=6566*n+455 ∧ (queue d b n).head?=some c := by
  have a (n : Nat) :
      result d b n≠0 ∧ symbol (result d b n)=c ↔ (queue d b n).head?=some c := by
    rw [ne_eq,(decoded _ _ _).1,(decoded _ _ _).2]
    cases queue d b n <;> simp
  constructor
  · rintro ⟨q,v,e,f⟩
    obtain ⟨n,u,rfl⟩ := (h.events _ _).mp f
    exact ⟨n,u,(a n).mp ⟨v,e⟩⟩
  rintro ⟨n,u,g⟩
  exact ⟨_,((a n).mpr g).1,((a n).mpr g).2,(h.events _ _).mpr ⟨n,u,rfl⟩⟩

theorem Track.shared (h : Track d i x b) (g : Track d i y c) (n : Nat) (j : Int)
    (l : j< -2) : run x (6566*n+5903) j=run y (6566*n+5903) j := by
  rw [run_add,run_add]
  exact (h n).common (g n) _ l

theorem Track.letters (h : Track d i x b) (j : Nat) (l : j<(block d b).length) :
    let n := j+2
    let c := (block d b)[j]
    run x (6566*n) (-301)=c ∧
    reports c (run x (6566*n+455)) ∧
    head (run x (6566*n+5903))=c := by
  have u : j≤span d := by
    rw [size] at l
    split at l
    · omega
    unfold span;omega
  obtain ⟨e,g⟩ := material d b j u
  rw [List.getElem?_eq_getElem l] at g
  exact ⟨(h _).raw.trans g,(h.report _ _).mpr
    ⟨j+2,rfl,by rw [e,List.head?_drop,List.getElem?_eq_getElem l]⟩,
    by rw [run_add];exact (h _).station.trans g⟩

theorem Track.readback (h : Track d i x b) :
    List.ofFn (fun j : Fin (block d b).length =>
      head (run x (6566*(j.val+2)+5903)))=block d b := by
  apply List.ext_getElem (by simp)
  intro j u l
  rw [List.getElem_ofFn]
  exact (h.letters j l).2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial
