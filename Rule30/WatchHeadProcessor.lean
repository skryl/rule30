import Rule30.WatchHeadArrival

/-!
An effective finite input patch on two fixed periodic backgrounds.
At the first arrival at the stationary detector the same controller
serves all operands and commands. The selector repeats indefinitely.
The program controls the first read. The later alternative operands are
raw bits of the growing word.
-/
namespace Rule30.HeadDispatch
open Ruler (frame add)
open Packet (Has evolve)
open Plan.Packed (join)

private theorem complement_table : ∀ u : Fin (2^6),
    let w := evolve (join 1 6 35 u.val) 5
    u.val.testBit 0=true ∨ u.val.testBit 1=true →
      w.testBit 1=(!w.testBit 0) := by
  decide +kernel

theorem Header.complement {x : Row} {j : Int} (h : Header x j)
    (v : x j=true ∨ x (j+1)=true) :
    frame x 5 (j-5)=(!frame x 5 (j-6)) := by
  obtain ⟨u,a⟩ := Switch.packed x j 6
  have k : Has x (j-6+↑(6:Nat)) 6 u.val := by
    rwa [show j-6+↑(6:Nat)=j by omega]
  have b := (Has.append h k).after 5 (m:=2) (by decide)
  have p := complement_table u
  dsimp only at p
  rw [b _ (by decide),b _ (by decide),a _ (by decide),a _ (by decide),
    show j-6+↑(5:Nat)+↑(0:Nat)=j-6+↑(5:Nat) by omega,
    show j-6+↑(5:Nat)+↑(1:Nat)=j-5+↑(5:Nat) by omega,
    show j+↑(0:Nat)=j by omega,Int.natCast_one] at p
  exact p v

/-- After two rounds the control cell is the complement of the
returned answer on every round. Thus a zero reads itself and a one
reads the alternate operand. -/
theorem Ready.branch {x : Row} {j : Int} (h : Ready x j) (n : Nat) (late : 2≤n) :
    let k := j-↑n
    let z := run x (5*n)
    z (k+1)=(!z k) ∧ run x (5*(n+1)) (k-1)=(!(z k && z (k+2))) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1+1 := ⟨n-2,by omega⟩
  have a := (h.forever m).header.fire.2
  rw [←add,←Nat.mul_succ] at a
  have v : frame x (5*(m+1)) (j-6*↑(m+1:Nat))=true ∨
      frame x (5*(m+1)) (j-6*↑(m+1:Nat)+1)=true := by
    rw [show j-6*↑(m+1:Nat)=j-6*↑m-6 by omega,
      show j-6*↑m-6+1=j-6*↑m-5 by omega]
    cases e : frame x (5*(m+1)) (j-6*↑m-6)
    · exact .inr (a e)
    exact .inl rfl
  have b := (h.forever (m+1)).header.complement v
  rw [←add,←Nat.mul_succ] at b
  dsimp only
  rw [frame,frame,
    show j-6*↑(m+1:Nat)-5+↑(5*(m+1+1):Nat)=j-↑(m+1+1:Nat)+1 by omega,
    show j-6*↑(m+1:Nat)-6+↑(5*(m+1+1):Nat)=j-↑(m+1+1:Nat) by omega] at b
  refine ⟨b,?_⟩
  have q := h.operation (m+1+1)
  dsimp only at q
  rw [q,b]
  cases run x (5*(m+1+1)) (j-↑(m+1+1:Nat)) <;> rfl

structure Input where
  delay : Nat
  pos : 0<delay
  near : Bool
  route : Bool
  invert : Bool
  far : Bool
  extra : Nat

namespace Input
variable (p : Input)

def ticks := 8*p.delay
def start : Int := -↑p.ticks
def target : Int := ↑p.ticks
def output := select p.near p.route p.invert p.far

def row : Row := fun i =>
  if i<p.start then arm p.ticks (p.start-1-i).toNat
  else if i=p.start then p.near
  else if i<p.target then false
  else if i=p.target then p.route
  else if i=p.target+1 then p.invert
  else if i=p.target+2 then p.far
  else if i=p.target+3 then true
  else p.extra.testBit (i-p.target-4).toNat

theorem length : 0<p.ticks := by have := p.pos;unfold ticks;omega

theorem rail : Left p.row p.start (arm p.ticks) := by
  intro i
  rw [row,if_pos (by omega),show (p.start-1-(p.start-1-↑i)).toNat=i by omega]

/-- The same period-29 left tail for all waiting distances and data. -/
theorem left (i : Nat) :
    p.row (p.start-1-↑(1+22*p.ticks:Nat)-↑i)=bed i := by
  rw [show p.start-1-↑(1+22*p.ticks:Nat)-↑i=p.start-1-↑(1+22*p.ticks+i:Nat) by omega,p.rail]
  exact arm.tail _ _

theorem right (i : Int) (h : p.target+4+↑p.extra.log2<i) : p.row i=false := by
  have a := p.length
  unfold target at h
  simp only [row,start,target,if_neg (show ¬i< -↑p.ticks by omega),
    if_neg (show i≠ -↑p.ticks by omega),if_neg (show ¬i< ↑p.ticks by omega),
    if_neg (show i≠ ↑p.ticks by omega),if_neg (show i≠ ↑p.ticks+1 by omega),
    if_neg (show i≠ ↑p.ticks+2 by omega),if_neg (show i≠ ↑p.ticks+3 by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega))

theorem channel : Gap p.row p.start p.ticks := by
  intro i l r
  unfold start at l r
  rw [row,if_neg (by unfold start;omega),if_neg (by unfold start;omega),
    if_pos (by unfold target;omega)]

theorem data :
    p.row p.start=p.near ∧ p.row p.target=p.route ∧
    p.row (p.target+1)=p.invert ∧ p.row (p.target+2)=p.far ∧
    p.row (p.target+3)=true := by
  have l := p.length
  simp (disch := omega) only [row,start,target,if_pos,if_neg,ite_true,and_self]

theorem first : Signal (run p.row p.ticks) 0 ∧ ∀ t<p.ticks, ¬Signal (run p.row t) 0 := by
  have w : Command p.row (p.start+16*↑p.delay) := by
    rw [show p.start+16*↑p.delay=p.target by unfold start target ticks;omega]
    exact .inr (.inr (.inr p.data.2.2.2.2))
  have h := (prepared p.delay p.rail).station p.delay p.pos p.channel w
  dsimp only at h
  rw [show p.start+↑(8*p.delay:Nat)=0 by unfold start ticks;omega] at h
  exact h

theorem ready : Ready (run p.row p.ticks) 0 := by
  have a := activated p.delay p.rail p.channel
  rw [show p.start+↑(8*p.delay:Nat)=0 by unfold start ticks;omega] at a
  exact a

theorem result : run p.row (p.ticks+5) (-1)=p.output := by
  have a := answer p.delay p.pos p.rail p.channel
  dsimp only at a
  obtain ⟨r,u,v,w,_⟩ := p.data
  rw [show p.start+↑(8*p.delay:Nat)-1= -1 by unfold start ticks;omega,
    show p.start+16*↑p.delay=p.target by unfold start target ticks;omega,r,u,v,w] at a
  exact a

/-- The record on every round is the literal output of the previous
selector. The register and alternatives move one site left per round. -/
theorem operation (n : Nat) :
    let z := run p.row (p.ticks+5*n)
    run p.row (p.ticks+5*(n+1)) (-↑n-1)=
      choose (z (-↑n)) (z (-↑n+1)) (z (-↑n+2)) := by
  have a := p.ready.operation n
  dsimp only at a
  rw [←run_add,←run_add,Int.zero_sub] at a
  exact a

theorem branch (n : Nat) (late : 2≤n) :
    let z := run p.row (p.ticks+5*n)
    z (-↑n+1)=(!z (-↑n)) ∧
    run p.row (p.ticks+5*(n+1)) (-↑n-1)=(!(z (-↑n) && z (-↑n+2))) := by
  have a := p.ready.branch n late
  dsimp only at a
  rw [←run_add,←run_add,Int.zero_sub] at a
  exact a

end Input
end Rule30.HeadDispatch
