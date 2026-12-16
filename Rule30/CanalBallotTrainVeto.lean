import Rule30.CanalBallotTrainPath
import Rule30.CanalBallotGateCycle

/-! Each regenerated occupancy cell independently selects a permanent
veto on a comparison trajectory. The first veto also changes the
complete display at the next port. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
open Screen (Seen)
open Meter.Thirteen
set_option Elab.async false

variable {x : Row} {b : Int} {t n j z : Nat}

theorem edit (h : Seen x b t n z) (j : Nat) :
    Seen (Gate.switch x (b+1+↑j) true) b t n (z ^^^ 2^j) := by
  constructor
  · intro i
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false,h.1]
  intro i l
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h.2 _ l,Gate.switch,Bool.and_true]
  by_cases g : i=j
  · subst i;simp
  rw [decide_eq_false (Ne.symm g),decide_eq_false (by omega)]

theorem low (h : Seen x b t n z) (l : j<n) : x (b+1+↑j)=z.testBit j :=
  (h.2 _ l).symm

theorem earlyRead (h : Seen x b 74 126 west100) :
    x (b+50)=true ∧ Gate.Tag.eighth x b=Cycle.pair ∧
    Gate.Tag.eighth (Gate.switch x (b+50) true) b=Cycle.solo := by
  have p : x (b+50)=true := by
    rw [show b+50=b+1+↑(49:Nat) by omega,low h (by decide)];decide
  have q : x (b+49)=false := by
    rw [show b+49=b+1+↑(48:Nat) by omega,low h (by decide)];decide
  have r : x (b+47)=true := by
    rw [show b+47=b+1+↑(46:Nat) by omega,low h (by decide)];decide
  simp [Gate.Tag.eighth,Gate.switch,p,q,r,Cycle.slot,Cycle.solo,Cycle.pair]

theorem lateRead (h : Seen x b 97 113 west123) :
    x (b+44)=true ∧ Gate.Tag.ninth x b=Cycle.solo ∧
    Gate.Tag.ninth (Gate.switch x (b+44) true) b=Cycle.pair := by
  have p : x (b+44)=true := by
    rw [show b+44=b+1+↑(43:Nat) by omega,low h (by decide)];decide
  have q : x (b+43)=false := by
    rw [show b+43=b+1+↑(42:Nat) by omega,low h (by decide)];decide
  have r : x (b+40)=true := by
    rw [show b+40=b+1+↑(39:Nat) by omega,low h (by decide)];decide
  simp [Gate.Tag.ninth,Gate.switch,p,q,r,Cycle.slot,Cycle.solo,Cycle.pair]

theorem earlySet (h : Seen x b 74 126 west100) :
    Lower (Gate.switch x (b+50) true) b 74 ∧
    earlyEdit.holds (Gate.switch x (b+50) true) b := by
  have r := edit h 49
  rw [show b+1+↑(49:Nat)=b+50 by omega] at r
  exact ⟨r.1,28,by decide,r.2⟩

theorem lateSet (h : Seen x b 97 113 west123) :
    Lower (Gate.switch x (b+44) true) b 97 ∧
    lateEdit.holds (Gate.switch x (b+44) true) b := by
  have r := edit h 43
  rw [show b+1+↑(43:Nat)=b+44 by omega] at r
  exact ⟨r.1,47,by decide,r.2⟩

theorem rewrite (h : Seen x b 74 126 west100) :
    let z := run (Gate.switch x (b+50) true) 23
    z (b+44)=false ∧ Gate.Tag.ninth z b=Cycle.pair := by
  obtain ⟨a,u⟩ := earlySet h
  have r := (Screen.transmit (s:=0)
    (Screen.ordinary (Gate.switch x (b+50) true) _ _ _) a u changed).2
  dsimp only
  rw [Gate.Tag.ninth,show b+44=b+1+↑(43:Nat) by omega,low r (by decide),
    show b+43=b+1+↑(42:Nat) by omega,low r (by decide),
    show b+40=b+1+↑(39:Nat) by omega,low r (by decide)]
  decide +kernel

theorem disabled (q : Screen.Clear (run x) 0 n b) (h : Seen (run x n) b t 11 0x1a7)
    (e : t%13=7) :
    Off x b ∧ Locked (run x n) b t := by
  have g : Locked (run x n) b t := ⟨h.1,0x1a7,by rw [e];decide,h.2⟩
  refine ⟨?_,g⟩
  intro k s
  by_cases l : s<n
  · simpa only [Nat.zero_add] using q s l k
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add]
  exact g.forever k i

theorem vetoEight (h : Seen x b 74 126 west100) :
    let z := Gate.switch x (b+50) true
    Off z b ∧ Locked (run z 284) b 358 := by
  obtain ⟨a,v⟩ := earlySet h
  obtain ⟨q,r⟩ := Screen.transmit (s:=0)
    (Screen.ordinary (Gate.switch x (b+50) true) _ _ _) a v earlyLock
  exact disabled q r (by decide)

theorem vetoNine (h : Seen x b 97 113 west123) :
    let z := Gate.switch x (b+44) true
    Off z b ∧ Locked (run z 196) b 293 := by
  obtain ⟨a,v⟩ := lateSet h
  obtain ⟨q,r⟩ := Screen.transmit (s:=0)
    (Screen.ordinary (Gate.switch x (b+44) true) _ _ _) a v lateLock
  exact disabled q r (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
