import Rule30.HiddenFollowTallyControl

/-!
A two-coordinate source. The second sample turns the first bit into
a 34-tick displacement. A unary program can then change the value
of the sampled cell without changing that displacement. At the exit
the two coordinates have four distinguishable arrival states.
-/
namespace Rule30.HiddenFollow.Phase.Cross
open Tally
open Bridge (Arrival)
open Unary (Op)
open Ruler (frame)

def sections : List Op → List Section
  | [] => [.sample]
  | q::u => .sample :: .panel q :: sections u

def eval (d : Bool) : List Op → Bool
  | [] => d
  | q::u => eval (q.apply d) u

def delta (e d : Bool) := 34*e.toNat+8*(!d).toNat

theorem size (u : List Op) : width (sections u)=1194+4983*u.length := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    rw [sections,width,width,ih,List.length_cons]
    change 1194+(3789+(1194+4983*u.length))=_
    omega

theorem op (s : State) (q : Op) :
    let a : List Section := [.sample,.panel q]
    legal s a=true ∧
    Tap.value (Tally.finish s a)=q.apply (Tap.value s) ∧
    duration s a+mark (Tally.finish s a)=mark s+3742 := by
  cases s <;> cases q <;> decide +kernel

theorem flip (s : State) :
    Tap.value (Section.sample.dest s)=(!Tap.value s) ∧
    Section.sample.cost s+mark (Section.sample.dest s)=
      mark s+871+34*(!Tap.value s).toNat := by
  cases s <;> decide +kernel

variable {x : Row} {j : Int} {p t : Nat} {s : State} {u : List Op} {v : List Section}

theorem lead (h : Placed x j p (sections u)) (r : Arrival x j p s t) :
    ∃ z w, Arrival x (j-4983*↑u.length) (p+32*u.length) z w ∧
      Section.sample.On x (j-4983*↑u.length) (p+32*u.length) ∧
      Tap.value z=eval (Tap.value s) u ∧ w+mark z=t+mark s+3742*u.length := by
  induction u generalizing j p s t with
  | nil =>
    rw [sections,Placed] at h
    refine ⟨s,t,?_⟩
    simpa [eval] using And.intro r h.1
  | cons q u ih =>
    have f : Placed x j p ([.sample,.panel q]++sections u) := h
    obtain ⟨l,e,g⟩ := op s q
    obtain ⟨a,b⟩ := f.travel r l
    obtain ⟨z,w,c,d,k,y⟩ := ih b a
    rw [e] at k
    rw [List.length_cons,eval,show j-4983*↑(u.length+1:Nat)=
        j-↑(width [.sample,.panel q])-4983*↑u.length by
          change _=j-↑(4983:Nat)-4983*↑u.length;omega,
      show p+32*(u.length+1)=p+shift [.sample,.panel q]+32*u.length by
        change _=p+32+32*u.length;omega]
    exact ⟨z,w,c,d,k,by omega⟩

theorem finish (h : Placed x j p (sections u)) (r : Arrival x j p s t) :
    let d := eval (Tap.value s) u
    let n := t+mark s+3742*u.length
    let k := j-1194-4983*↑u.length
    Tap.Core (frame x n) k d ∧
      Arrival x k (p+13+32*u.length) (Tap.out d) (n+Tap.delay d) := by
  obtain ⟨z,w,a,b,e,f⟩ := lead h r
  have m := Tap.enter a.2.1 ((b.wait a.1).rephase a.2.2)
  have g := Section.pass b a rfl
  have y : Section.sample.dest z=Tap.out (Tap.value z) ∧
      Section.sample.cost z=mark z+Tap.delay (Tap.value z) := by cases z <;> decide
  rw [←Ruler.add] at m
  rw [y.1,y.2,←Nat.add_assoc,e,f] at g
  rw [e,show w+(Tap.start z+1)=t+mark s+3742*u.length from f] at m
  dsimp only
  rw [show j-1194-4983*↑u.length=j-4983*↑u.length-1194 by omega,
    show p+13+32*u.length=p+32*u.length+13 by omega]
  exact ⟨m,g⟩

theorem second (h : Placed x j p (.sample :: sections u)) (r : Arrival x j p s t) :
    let e := !Tap.value s
    let d := eval e u
    let n := t+mark s+871+3742*u.length
    let k := j-2388-4983*↑u.length
    Tap.Core (frame x (n+34*e.toNat)) k d ∧
      Arrival x k (p+26+32*u.length) (Tap.out d) (n+383+delta e d) := by
  rw [Placed] at h
  have g := finish h.2 (Section.pass h.1 r rfl)
  dsimp only at g ⊢
  rw [Nat.add_assoc t _ (mark _),(flip s).1,(flip s).2] at g
  have e : ∀d : Bool, Tap.delay d=383+8*(!d).toNat := by decide
  rw [e] at g
  rw [show j-2388-4983*↑u.length=j-↑Section.sample.size-1194-4983*↑u.length by
        change _=j-↑(1194:Nat)-1194-4983*↑u.length;omega,
      show p+26+32*u.length=p+Section.sample.advance+13+32*u.length by
        change _=p+13+13+32*u.length;omega]
  unfold delta
  constructor
  · rw [show t+mark s+871+3742*u.length+34*(!Tap.value s).toNat=
          t+(mark s+871+34*(!Tap.value s).toNat)+3742*u.length by omega]
    exact g.1
  · apply Eq.mp _ g.2; congr 1 <;> omega

end Rule30.HiddenFollow.Phase.Cross
