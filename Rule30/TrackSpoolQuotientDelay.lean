import Rule30.HiddenFollowNand
import Rule30.HiddenFollowTallyControl

/-!
One variable-length contribution to a pulse delay. An independent
binary input at a live NAND slot is copied into a fresh physical
control bit. The bit gates a weight k through 45*k timed repetitions.
At the last boundary both choices have the same pulse protocol and
the same space consumption. A one advances the pulse by 3060*k ticks.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open Bridge (Arrival)
open Ruler (frame)

def Pulse (x : Row) (j : Int) (p t : Nat) := Arrival x j p .low (t+22)

def rail (k : Nat) := List.replicate (45*k) (Tally.Job.mk true .hold)
def space (k : Nat) := 8649+555930*k
def phase (k : Nat) := 61+4050*k
def fast (k : Nat) := 6467+415170*k
def period (k : Nat) (b : Bool) := fast k + if b then 0 else 3060*k

def Slot (x : Row) (j : Int) (p k : Nat) (b : Bool) :=
  Nand.Stock x j p b ∧
  Tally.Placed x (j-2472) (p+16) (.sample::Tally.program (rail k))

variable {x : Row} {j : Int} {p t k : Nat} {b : Bool}

theorem source (h : Pulse x j p t) : (p+t)%34=30 := by
  have e := h.2.2
  rw [show State.low.phase=18 by rfl] at e
  omega

theorem enter (h : Pulse x j p t) : Nand.Port (frame x t) j true := by
  refine ⟨?_,?_,by decide⟩
  · intro i l
    rw [←Ruler.add]
    have a := source h
    change i<22 at l
    exact (h.1 (t+i) (by omega)).rephase (by change (p+(t+i))%34=(30+i)%34;omega)
  rw [←Ruler.add]
  exact h.2.1

theorem ready (h : Pulse x j p t) (s : Nand.Stock x j p b) :
    Nand.Stock (frame x t) j 30 b := by
  have z := s.wait (t:=t) (fun i l => h.1 i (by omega))
  rw [Nand.Stock,Nand.slab,source h] at z
  exact z

theorem read (h : Pulse x j p t) (s : Nand.Stock x j p b) :
    frame x (t+905) (j-1210)=b ∧ frame x (t+1854) (j-2472)=(!b) := by
  obtain ⟨d,y⟩ := (enter h).arrive (ready h s)
  have e := d.raw
  have a := ((enter h).step (ready h s)).1.raw
  rw [←Ruler.add] at e a
  exact ⟨e,by rw [a,Nand.op,Bool.true_and]⟩

theorem launch (h : Pulse x j p t) (s : Nand.Stock x j p b) :
    Arrival x (j-2472) (p+16) (Nand.st (!b)) (t+1854+Nand.lag (!b)) := by
  obtain ⟨a,y⟩ := (enter h).step (ready h s)
  rw [Nand.op,Bool.true_and,←Ruler.add] at a
  refine ⟨?_,?_,?_⟩
  · intro i l
    have g := source h
    by_cases c : i<t
    · exact (s.wait (t:=i) (fun k e => h.1 k (by omega))).exposed.rephase (by omega)
    by_cases d : i<t+1854
    · have z := y (i-t) (by omega)
      rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at z
      exact z.rephase (by omega)
    have z := a.1 (i-(t+1854)) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at z
    exact z.rephase (by omega)
  · rw [Ruler.add]
    exact a.2.1
  have g := source h
  have e := a.2.2
  omega

theorem charge (b : Bool) (n : Nat) :
    Tally.total b (List.replicate n ⟨true,.hold⟩)=(if b then (n:Int) else -↑n) := by
  induction n with
  | zero => simp [Tally.total]
  | succ n ih =>
    rw [List.replicate_succ,Tally.total,show Unary.Op.hold.apply b=b by rfl,ih]
    cases b <;> simp [Tally.Job.delta] <;> omega

theorem sample (h : Pulse x j p t) (s : Slot x j p k b) :
    ∃o u, Arrival x (j-3666) (p+29) o u ∧
      Tally.Placed x (j-3666) (p+29) (Tally.program (rail k)) ∧
      Tap.value o=b ∧ u+Tally.mark o=t+3247 := by
  have g := s.2
  rw [Tally.Placed] at g
  have a := Tally.Section.pass g.1 (launch h s.1) rfl
  rw [show j-2472-↑Tally.Section.sample.size=j-3666 by
    rw [show Tally.Section.sample.size=1194 by rfl];omega,
    show p+16+Tally.Section.sample.advance=p+29 by rfl] at a g
  refine ⟨_,_,a,g.2,by cases b <;> decide,?_⟩
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]
  have e : ∀d : Bool,1854+(Nand.lag (!d)+(Tally.Section.sample.cost (Nand.st (!d)) +
      Tally.mark (Tally.Section.sample.dest (Nand.st (!d)))))=3247 := by decide
  exact congrArg (Nat.add t) (e b)

theorem live (h : Pulse x j p t) (s : Slot x j p k b) :
    Tally.Live (frame x (t+3247)) (j-4860) b (rail k) := by
  obtain ⟨o,u,a,y,z,r⟩ := sample h s
  have f := Tally.live y a
  rw [z,r,show j-3666-1194=j-4860 by omega] at f
  exact f

theorem raw (h : Pulse x j p t) (s : Slot x j p k b) :
    frame x (t+3247) (j-4341)=b := by
  have z := (live h s).1.raw
  rwa [show j-4860+519=j-4341 by omega] at z

theorem advance (h : Pulse x j p t) (s : Slot x j p k b) :
    Pulse x (j-↑(space k)) (p+phase k) (t+period k b) := by
  obtain ⟨o,u,a,y,z,r⟩ := sample h s
  have g : Tally.Placed x (j-3666) (p+29) (Tally.assemble (rail k)++Tally.program []) := y
  obtain ⟨v,n,c,d,_,e⟩ := Tally.execute g a
  have f := Tally.terminal d c
  rw [z,r,rail,List.length_replicate,charge] at e
  rw [rail,List.length_replicate] at f
  rw [show j-3666-12354*↑(45*k:Nat)-4983=j-↑(space k) by unfold space;omega,
    show p+29+90*(45*k)+32=p+phase k by unfold phase;omega,
    show n+Tally.mark v+3242=t+period k b+22 by
      unfold period fast
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega] at f
  exact f

end Rule30.TrackSpool.Quotient.Delay
