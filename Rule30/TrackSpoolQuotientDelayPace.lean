import Rule30.TrackSpoolQuotientDelaySignal

/-!
A finer weighted pulse. One inverting half of a counting job keeps
the Boolean register unchanged and charges 34 ticks on a zero.
Weights are arbitrary natural numbers, including odd values.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace
open HiddenFollow.Phase
open Bridge (Arrival)
open Ruler (frame)

def half : List Tally.Section := [.sample,.sample,.panel .invert]
def line : Nat → List Tally.Section
  | 0 => Tally.close
  | k+1 => half++line k

def space (k : Nat) := 8649+6177*k
def phase (k : Nat) := 61+45*k
def fast (k : Nat) := 6467+4613*k
def period (k : Nat) (b : Bool) := fast k + if b then 0 else 34*k

def Slot (x : Row) (j : Int) (p k : Nat) (b : Bool) :=
  Nand.Stock x j p b ∧
  Tally.Placed x (j-2472) (p+16) (.sample::line k)

theorem one (s : State) :
    Tally.width half=6177 ∧ Tally.shift half=45 ∧ Tally.legal s half=true ∧
    Tap.value (Tally.finish s half)=Tap.value s ∧
    Tally.duration s half+Tally.mark (Tally.finish s half)=
      Tally.mark s+4613+(if Tap.value s then 0 else 34) := by
  cases s <;> decide +kernel

theorem length (k : Nat) : Tally.width (line k)=6177*k+4983 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [line,Tally.size,(one .base).1,ih];omega

variable {x : Row} {j : Int} {p t k : Nat} {b : Bool} {s : State}

theorem transit (h : Tally.Placed x j p (line k)) (r : Arrival x j p s t) :
    Arrival x (j-6177*↑k-4983) (p+45*k+32) State.low
      (t+Tally.mark s+3242+4613*k+(if Tap.value s then 0 else 34*k)) := by
  induction k generalizing j p s t with
  | zero =>
    have a := Tally.terminal h r
    simpa using a
  | succ k ih =>
    rw [line] at h
    obtain ⟨w,l,g,y,z⟩ := one s
    obtain ⟨a,d⟩ := h.travel r g
    have next := ih d a
    rw [w,l,y,
      show j-↑(6177:Nat)-6177*↑k-4983=j-6177*↑(k+1:Nat)-4983 by omega,
      show p+45+45*k+32=p+45*(k+1)+32 by omega,
      show t+Tally.duration s half+Tally.mark (Tally.finish s half)+3242+4613*k+
            (if Tap.value s then 0 else 34*k)=
          t+Tally.mark s+3242+4613*(k+1)+(if Tap.value s then 0 else 34*(k+1)) by
        cases h0 : Tap.value s <;> simp [h0] at z ⊢ <;> omega] at next
    exact next

theorem sample (h : Pulse x j p t) (d : Slot x j p k b) :
    ∃o u, Arrival x (j-3666) (p+29) o u ∧
      Tally.Placed x (j-3666) (p+29) (line k) ∧
      Tap.value o=b ∧ u+Tally.mark o=t+3247 := by
  have g := d.2
  rw [Tally.Placed] at g
  have a := Tally.Section.pass g.1 (launch h d.1) rfl
  rw [show j-2472-↑Tally.Section.sample.size=j-3666 by
    rw [show Tally.Section.sample.size=1194 by rfl];omega,
    show p+16+Tally.Section.sample.advance=p+29 by rfl] at a g
  refine ⟨_,_,a,g.2,by cases b <;> decide,?_⟩
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
  have e : ∀d : Bool,1854+(Nand.lag (!d)+(Tally.Section.sample.cost (Nand.st (!d)) +
      Tally.mark (Tally.Section.sample.dest (Nand.st (!d)))))=3247 := by decide
  exact congrArg (Nat.add t) (e b)

theorem raw (h : Pulse x j p t) (d : Slot x j p k b) :
    frame x (t+3247) (j-4341)=b := by
  obtain ⟨o,u,a,y,z,r⟩ := sample h d
  have e : frame x (u+Tally.mark o) (j-3666-675)=Tap.value o := by
    cases k with
    | zero => exact Tally.Placed.raw (v:=[.panel .one]) y a
    | succ k =>
      rw [line,half] at y
      simp only [List.cons_append,List.nil_append] at y
      exact y.raw a
  rwa [z,r,show j-3666-675=j-4341 by omega] at e

theorem advance (h : Pulse x j p t) (d : Slot x j p k b) :
    Pulse x (j-↑(space k)) (p+phase k) (t+period k b) := by
  obtain ⟨o,u,a,y,z,r⟩ := sample h d
  have e := transit y a
  rw [z,r,show j-3666-6177*↑k-4983=j-↑(space k) by unfold space;omega,
    show p+29+45*k+32=p+phase k by unfold phase;omega,
    show t+3247+3242+4613*k+(if b then 0 else 34*k)=t+period k b+22 by
      unfold period fast
      split <;> omega] at e
  exact e

end Rule30.TrackSpool.Quotient.Delay.Pace
