import Rule30.CompassBellApertureSevenCircuitPorts

/-!
There are fourteen distinct, temporally ordered active instructions
per transit on the same unedited binary tag orbit. Each of these
head ones was appended by the program after it started.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open ScanHead

def launchAt (N : Nat) (a b : Bool) (t : Nat → Nat) (n : Nat) (p : Port) :=
  whenAt (source N a b) t (event n p) (indexAt N n p) (operand a b p)

theorem sameFrame (w : List Bool) (t : Nat → Nat) (d : Nat) {i j : Nat}
    (h : i<j) (a b : Bool) : whenAt w t d i a<whenAt w t d j b := by
  have k := Edge.reader.small (symbol d (Scan.binary a false))
  rw [show Edge.reader.base=423 by decide +kernel] at k
  unfold whenAt relative
  omega

theorem sequence {N : Nat} {a b : Bool} {t : Nat → Nat}
    (v : Schedule (source N a b) (time N) t)
    (n m : Nat) (h : n<N) (g : m<N) (p q : Port) (e : n<m ∨ n=m ∧ p<q) :
    launchAt N a b t n p<launchAt N a b t m q := by
  have f : event n p<event m q ∨
      event n p=event m q ∧ indexAt N n p<indexAt N m q := by
    rcases e with l|⟨rfl,l⟩
    · have u := (portValue p a b).2.2.2.1
      unfold event time;omega
    have u := portOrder p q l
    unfold event indexAt;omega
  rcases f with r|⟨r,z⟩
  · exact ScanHead.ordered v (atCommand v n h p) (atCommand v m g q) r (limits g q).2
  rw [launchAt,launchAt,r]
  exact sameFrame _ _ _ z _ _

def selected (a b : Bool) (p : Port) :=
  address (726+tickAt p) (Scan.binary (operand a b p) false)

theorem instruction {N : Nat} {a b : Bool} {t : Nat → Nat}
    (v : Schedule (source N a b) (time N) t) (n : Nat) (h : n<N) (p : Port) :
    let w := source N a b
    let j := launchAt N a b t n p
    (tape w).length≤j ∧
      Active (726+tickAt p) (Scan.binary (operand a b p) false)
        (iterateSource CTS.next (start w) j) ∧
      ∀ i<j,¬Edge.reader.Mark (iterateSource CTS.next (start w) i) := by
  obtain ⟨_,_,l,e,u⟩ := atCommand v n h p
  refine ⟨l,?_,u⟩
  dsimp only [launchAt]
  simpa only [Active,address,symbol,phaseAt] using e

theorem generatedCommands (N : Nat) (a b : Bool) :
    let w := source N a b
    Halts CTS.next Edge.target.marked (start w) ∧
    ∃ j : Nat → Port → Nat,
      (∀ n<N,∀ p,
        (tape w).length≤j n p ∧
        Active (726+tickAt p) (Scan.binary (operand a b p) false)
          (iterateSource CTS.next (start w) (j n p)) ∧
        ∀ i<j n p,¬Edge.reader.Mark (iterateSource CTS.next (start w) i)) ∧
      (∀ n<N,∀ m<N,∀ p q,n<m ∨ n=m ∧ p<q → j n p<j m q) := by
  obtain ⟨t,h⟩ := running N a b
  exact ⟨sourceMark N a b,launchAt N a b t,instruction h,
    fun n l m r p q e => sequence h n m l r p q e⟩

theorem distinctControl (a : Bool) :
    selected a false 5≠selected a true 5 ∧ selected a false 8≠selected a true 8 := by
  constructor
  · intro h
    have e := ScanHead.distinct (726+tickAt 5) (x:=Scan.binary true false) (y:=Scan.binary false false) h
    exact (show Scan.binary true false≠Scan.binary false false by decide) e
  intro h
  have e := ScanHead.distinct (726+tickAt 8) (x:=Scan.binary true false) (y:=Scan.binary false false) h
  exact (show Scan.binary true false≠Scan.binary false false by decide) e

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
