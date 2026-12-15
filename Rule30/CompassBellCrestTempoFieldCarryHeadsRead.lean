import Rule30.CompassBellCrestTempoFieldCarryHeadsPace

/-! Both real launches of each Queue job agree with consecutive
generated cyclic tag commands. Two adjacent cells suffice at the
first date. A second version reads the actual first Queue tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity job sense Touch)

def firstRead (x : Row) (j : Int) :=
  (atPhase (x (j-1103)) (!x (j-1063)),some (!x (j-1063)))
def compact (x : Row) (j : Int) :=
  (atPhase (x (j-1101)) (x (j-1100)),some (x (j-1100)))
def secondRead (x : Row) (j : Int) :=
  let t := sense x j
  (atPhase t.1 t.2.1+1,some t.2.2)
def marker (x : Row) (j : Int) := secondRead x j=(28,some true)
def reads (w : Word) (i : Nat) (j : Int) :=
  let x := scene w i
  let y := scene w (i+1)
  firstRead x j=head (go (start w) i) ∧ compact x j=firstRead x j ∧
    secondRead y j=head (go (start w) (i+1))

variable {x : Row} {n t : Nat} {j : Int} {v : List Card} {q a b : Bool}

theorem cells (h : Touch x n t j v q a b) :
    let u := run x (t-delay a)
    u (j-1103)=q ∧ u (j-1101)=q ∧ u (j-1100)=a ∧ u (j-1063)=(!a) := by
  refine ⟨?_,?_,?_,h.launch.2.1⟩
  · obtain ⟨rfl,p,rfl,_,r⟩ := h
    let j := slot n (job q b::v)
    have z := (installed r).arrive.1 (j-1103) (by unfold j;omega)
    rw [plug,if_neg (by unfold j;omega),
      show (j-1103-(slot n (job q b::v)-1111)).toNat=8 by unfold j;omega] at z
    rw [Nat.add_sub_cancel,run_add]
    exact z.trans (by cases q <;> cases b <;> decide)
  · obtain ⟨rfl,p,rfl,_,r⟩ := h
    let j := slot n (job q b::v)
    have z := (installed r).arrive.1 (j-1101) (by unfold j;omega)
    rw [plug,if_neg (by unfold j;omega),
      show (j-1101-(slot n (job q b::v)-1111)).toNat=10 by unfold j;omega] at z
    rw [Nat.add_sub_cancel,run_add]
    exact z.trans (by cases q <;> cases b <;> decide)
  obtain ⟨rfl,p,rfl,_,r⟩ := h
  have z := (installed r).arrive.2 0 (by decide)
  rw [Nat.add_sub_cancel,run_add]
  rw [Int.natCast_zero,Int.add_zero] at z
  exact z.trans (by cases a <;> cases q <;> cases b <;> decide)

theorem readPair (w : Word) (i : Nat) (j : Int) (v : List Card) (q a b : Bool)
    (h : Touch (seed w) (count w) (stamp w (i+1)) j v q a b)
    (e : stamp w (i+1)=stamp w i+delay a)
    (r : pair (go (start w) i)=expect q a (job q b).fresh) :
    reads w i j := by
  have f := cells h
  dsimp only at f
  rw [e,Nat.add_sub_cancel] at f
  have g := (h.response false).1
  rw [Phase.pulseAt,Duo.mark,if_neg (by decide),Bool.xor_false] at g
  dsimp only [reads,scene,firstRead,compact,secondRead]
  rw [f.1,f.2.1,f.2.2.1,f.2.2.2,Bool.not_not,g,nextStep]
  exact ⟨(congrArg Prod.fst r).symm,rfl,(congrArg Prod.snd r).symm⟩

theorem dataRead (u v : Word) (b : Bool) :
    let w := u++b::v
    reads w (command w u) (spot w u) := by
  apply readPair _ _ _ (Phase.remaining v) false (parity u) b
  · rw [(hits u v b).2]
    exact dataTouch u v b
  · rw [(hits u v b).1,(hits u v b).2]
  exact dataPair u v b

theorem lastRead (w : Word) : reads w (command w w+3) (spot w w) := by
  apply readPair _ _ _ [] true (parity w) true
  · rw [show command w w+3+1=probe w by rfl,(sentinel w).2]
    exact lastTouch w
  · rw [show command w w+3+1=probe w by rfl,(sentinel w).1,(sentinel w).2]
  exact finalPair w

theorem terminalRead (w : Word) :
    marker (scene w (probe w)) (spot w w) ↔ target.marked (go (start w) (probe w)) := by
  have h : secondRead (scene w (probe w)) (spot w w)=head (go (start w) (probe w)) :=
    (lastRead w).2.2
  rw [marker,h,(checkPath w).1,testTerminal,terminal]
  cases parity w
  · exact iff_of_false (fun g => by have : (12:Nat)=28 := congrArg Prod.fst g;omega)
      (by decide)
  exact iff_of_true rfl rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
