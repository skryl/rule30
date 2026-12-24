import Rule30.BobbinRelayRailTwentyThreeWatch

/-! At the entrance to each period-23 memory tile, the same two incoming cells control both the stored operand and its neighboring target. We treat two inputs as the same command precisely when both controls agree. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def pin (i : Nat) : Int := -372*↑i-5
def sample (x : Row) (i t : Nat) : Row := fun j => frame x t (pin i+j)
def idle (a : Data) := board 0 a

def command (w : Row) : Bool × Bool := (w 1 || w 2, w 1)

def tailEq (v w : Row) := ∀j≤0,v j=w j

def intact (x : Row) (a : Data) (i t : Nat) :=
  command (sample x i t)=command (sample (idle a) i t)

structure Contact (x : Row) (a : Data) (i t : Nat) : Prop where
  changed : ¬ intact x a i t
  before : ∀u<t,intact x a i u

variable {x y : Row} {a : Data} {i t : Nat}

theorem tick (x : Row) (i t : Nat) (j : Int) :
    sample x i (t+1) j =
      (sample x i t j ^^ (sample x i t (j+1) || sample x i t (j+2))) := by
  simp only [sample,frame,Rule30.run,Rule30.step,localRule]
  congr 2 <;> congr 1 <;> omega

theorem write (x : Row) (i t : Nat) :
    let w := sample x i t
    sample x i (t+1) 0 = (w 0 ^^ (command w).1) ∧
    sample x i (t+1) (-1) = (w (-1) ^^ (w 0 || (command w).2)) :=
  ⟨tick x i t 0,tick x i t (-1)⟩

theorem hold (h : tailEq (sample x i t) (sample y i t))
    (c : command (sample x i t)=command (sample y i t)) :
    tailEq (sample x i (t+1)) (sample y i (t+1)) := by
  intro j l
  rcases show j=0 ∨ j= -1 ∨ j≤ -2 by omega with e|e|e
  · rw [e,(write _ _ _).1,(write y _ _).1,h 0 (by decide),c]
  · rw [e,(write _ _ _).2,(write y _ _).2,h (-1) (by decide),h 0 (by decide),c]
  rw [tick,tick y,h _ l,h _ (by omega),h _ (by omega)]

theorem shield (e : ∀ j≤0,x j=idle a j) (q : ∀u<t,intact x a i u) :
    tailEq (sample x i t) (sample (idle a) i t) := by
  induction t with
  | zero =>
    intro j h
    exact e _ (by unfold pin;omega)
  | succ t ih =>
    exact hold (ih (fun u l => q u (by omega))) (q t (by omega))

theorem Contact.fresh (h : Contact x a i t) (e : ∀j≤0,x j=idle a j) :
    tailEq (sample x i t) (sample (idle a) i t) := shield e h.before

theorem Contact.later (h : Contact x a i t) {j u : Nat} (ij : i<j)
    (e : ∀z≤0,x z=idle a z) (b : Contact x a j u) :
    t+186*(j-i)≤u := by
  apply Nat.le_of_not_gt
  intro fail
  let r := min t u
  have s := shield (i:=i) (t:=r) e (fun k l => h.before k (by unfold r at *;omega))
  have f (d : Int) (l : d≤2) : sample x j u d=sample (idle a) j u d := by
    rw [sample,sample,show u=r+(u-r) by unfold r;omega,Ruler.add,Ruler.add]
    apply light_cone
    intro z _ hz
    have a1 := s (z-pin i) (by unfold pin at hz ⊢;unfold r at *;omega)
    rw [sample,sample,show pin i+(z-pin i)=z by omega] at a1
    exact a1
  exact b.changed (by rw [intact,command,command,f _ (by decide),f _ (by decide)])

theorem Contact.unique (h : Contact x a i t) {u : Nat} (g : Contact x a i u) : t=u := by
  rcases Nat.lt_trichotomy t u with l|e|l
  · exact False.elim (h.changed (g.before t l))
  · exact e
  exact False.elim (g.changed (h.before u l))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
