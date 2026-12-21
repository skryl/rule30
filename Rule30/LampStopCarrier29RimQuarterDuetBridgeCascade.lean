import Rule30.LampStopCarrier29RimQuarterDuetBridgeTap

/-! At rounds 8i+6 the generated high operand controls a second pair and
its new high operand in turn controls a third pair. Both effects are visible.
The calculation uses the four nearest rays of the same transfer plate. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Tap

abbrev Group4 := Digit × Digit
def block (x : Row) (n : Nat) : Group4 := (atRay x n,atRay x (n+2))
def update (p : Group4) (q : Carry) : Group4 :=
  (tick p.1 q,tick p.2 (Growth.triple p.1.1 p.1.2))
def apply4 (p : Group4) (v : Trace) := v.foldl update p
def cells (x : Row) (n : Nat) := block (frame x 8) (n+11)

variable {x : Row} {n i r : Nat} {b : Bool} {v : Trace}

theorem step4 (x : Row) (n : Nat) :
    block (frame x 1) n=update (block x n) (trit x n 0) := by
  rw [block,step,step]
  simp only [Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
  rw [show 2-↑(n+2:Nat)=(-↑n:Int) by omega,show 1-↑(n+2:Nat)=(-↑(n+1:Nat):Int) by omega]
  rfl

theorem run4 (h : Shows x n v) :
    block (frame x v.length) n=apply4 (block x n) v := by
  induction v generalizing x with
  | nil => rw [List.length_nil,Ruler.origin];rfl
  | cons q v ih =>
    have a : Shows (frame x 1) n v := by
      intro j l
      have z := h (j+1) (by simp;omega)
      rw [List.getElem_cons_succ] at z
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
      exact z
    rw [List.length_cons,Nat.add_comm,Ruler.add,ih a,step4,h _ (by simp)]
    rfl

/-- When the third pair is even the next two rounds preserve its low bit.
Its high bit toggles precisely on a wrap of the second pair. -/
theorem count4 (p : Group4) :
    let u := apply4 p warmup
    let w := apply4 (apply4 p rounds2) warmup
    u.2.1=false → w.2=(false,u.2.2 ^^ decide (number u.1=3)) := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  revert a b c d
  decide +kernel

theorem warm4 (a : Working x n r b) :
    cells x n=apply4 (block x (n+11)) warmup := by
  have f := Sensor.reads (q:=false) (by intro h;contradiction) a.data (front a)
  exact run4 f.1

theorem carry (a : Working x n r b) (h : 2≤r) :
    (cells x n).2.1=false →
    (cells (frame x 928) n).2=((false,(cells x n).2.2 ^^ decide (atEight x n=3))) := by
  have u := ahead (j:=1) a h
  have v : Shows x n (periods 2) := by
    intro j l
    have z := a.pause j (by simp [periods] at l ⊢;omega)
    simp only [periods,List.getElem_map,List.getElem_range] at z ⊢
    exact z
  have w := run4 (traffic a.data v)
  rw [length_send,show (periods 2).length=928 by simp [periods]] at w
  rw [show atEight x n=number (cells x n).1 by rfl,warm4 u,w,warm4 a]
  exact count4 _

def bitAt (i : Nat) := decide (1≤i%8 ∧ i%8≤4)

theorem flagStep (i : Nat) :
    (bitAt i ^^ decide (3-i%4=3))=bitAt (i+1) := by
  unfold bitAt
  by_cases h : i%4=0
  · rw [decide_eq_true (by omega : 3-i%4=3),Bool.xor_true]
    by_cases g : i%8=0
    · rw [decide_eq_false (by omega : ¬(1≤i%8 ∧ i%8≤4)),
        decide_eq_true (by omega : 1≤(i+1)%8 ∧ (i+1)%8≤4)]
      rfl
    rw [decide_eq_true (by omega : 1≤i%8 ∧ i%8≤4),
      decide_eq_false (by omega : ¬(1≤(i+1)%8 ∧ (i+1)%8≤4))]
    rfl
  rw [decide_eq_false (by omega : ¬3-i%4=3),Bool.xor_false,decide_eq_decide]
  omega

theorem phase4 (a : Working x n r b) (v : cells x n=((true,true),(false,false)))
    (h : 2*i≤r) :
    let y := frame x (464*(2*i))
    atEight y n=3-i%4 ∧ (cells y n).2=(false,bitAt i) := by
  have g : atEight x n=3 := (congrArg (fun z : Group4 => number z.1) v)
  induction i with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin]
    exact ⟨g,congrArg Prod.snd v⟩
  | succ i ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    rw [show 464*(2*(i+1))=464*(2*i)+928 by omega,Ruler.add]
    have f := ahead (j:=i) a (by omega)
    have z := carry f (by omega) (congrArg Prod.fst q)
    rw [q,p,flagStep] at z
    exact ⟨by rw [next f (by omega),p];omega,z⟩

theorem invoke (l : (x (-↑(n+9:Nat)) || x (-↑(n+10:Nat)))=true) :
    rest (frame x 1) n=pulse (x (-↑(n+10:Nat))) (rest x n) := by
  rw [rest,step,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show 2-↑(n+11:Nat)=(-↑(n+9:Nat):Int) by omega,
    show 1-↑(n+11:Nat)=(-↑(n+10:Nat):Int) by omega,rest]
  generalize x (-↑(n+9:Nat))=k at l ⊢
  generalize x (-↑(n+10:Nat))=z at l ⊢
  generalize atRay x (n+11)=p
  rcases p with ⟨a,c⟩
  revert k z a c
  decide +kernel

/-- One controlled increment or complement launches the next. -/
theorem cascade (p : (x (-↑(n+9:Nat)) || x (-↑(n+10:Nat)))=true) (q : rest x n=0)
    (s : atRay x (n+13)=(false,b)) :
    rest (frame x 1) n=pulse (x (-↑(n+10:Nat))) 0 ∧
    rest (frame x 1) (n+2)=2*b.toNat ∧
    rest (frame x 2) (n+2)=pulse (x (-↑(n+10:Nat))) (2*b.toNat) := by
  have e : atRay x (n+11)=(false,false) := by
    apply (show ∀a c : Bool,number (a,c)=0 → (a,c)=(false,false) by decide)
    exact q
  have h : x (-↑(n+11:Nat))=false := congrArg Prod.fst e
  have g : x (-↑(n+12:Nat))=false := congrArg Prod.snd e
  have i : frame x 1 (-↑(n+2+9:Nat))=true := by
    rw [Three.drift x 0,Ruler.origin,
      show n+2+9=n+11 by omega,show (-↑(n+11:Nat):Int)+1= -↑(n+10:Nat) by omega,
      show (-↑(n+11:Nat):Int)+2= -↑(n+9:Nat) by omega,h,Bool.or_comm,p]
    rfl
  have j : frame x 1 (-↑(n+2+10:Nat))=x (-↑(n+10:Nat)) := by
    rw [Three.drift x 0,Ruler.origin,show n+2+10=n+12 by omega,
      show (-↑(n+12:Nat):Int)+1= -↑(n+11:Nat) by omega,
      show (-↑(n+12:Nat):Int)+2= -↑(n+10:Nat) by omega,g,h]
    simp
  have z : rest (frame x 1) (n+2)=2*b.toNat := by
    rw [rest,show n+2+11=n+13 by omega,step,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
      show 2-↑(n+13:Nat)=(-↑(n+11:Nat):Int) by omega,
      show 1-↑(n+13:Nat)=(-↑(n+12:Nat):Int) by omega,s,h,g]
    cases b <;> rfl
  rw [invoke p,q,show frame x 2=frame (frame x 1) 1 from Ruler.add x 1 1,
    execute i,j,z]
  exact ⟨rfl,rfl,rfl⟩

end Tap
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
