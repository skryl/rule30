import Rule30.HiddenFollowNand

/-!
A single indefinitely long stream of raw operands. The previous
register result is physically the first operand of the next NAND.
The late assignment theorem tests the second operand at its one
live cell with all following plates still in place.
-/
namespace Rule30.HiddenFollow.Phase.Nand
open HiddenTile
open HiddenTile.Relay (put)
open Pair (Bits Initial)
open Ruler (frame)
open Rotor.Gate (start)

def tail (f : Bits) : Bits := fun k => f (k+1)

def Line (x : Row) (j : Int) (p : Nat) (f : Bits) :=
  ∀k : Nat, Stock x (j-2472*↑k) (p+16*k) (f k)

def Running (x : Row) (j : Int) (a : Bool) (f : Bits) :=
  Port x j a ∧ Line x j 30 f

def eval (a : Bool) (f : Bits) : Nat → Bool
  | 0 => a
  | k+1 => op (eval a f k) (f k)

variable {x : Row} {j : Int} {a : Bool} {f g v : Bits} {p t k : Nat}

theorem Line.head (h : Line x j p f) : Stock x j p (f 0) := by simpa using h 0

theorem Line.tail (h : Line x j p f) : Line x (j-2472) (p+16) (Nand.tail f) := by
  intro i
  have e := h (i+1)
  rwa [show j-2472*↑(i+1:Nat)=j-2472-2472*↑i by omega,
    show p+16*(i+1)=p+16+16*i by omega] at e

theorem Line.phase {q : Nat} (h : Line x j p f) (e : p%34=q%34) : Line x j q f := by
  intro i
  have b := h i
  rw [Stock,slab,show (q+16*i)%34=(p+16*i)%34 by omega]
  exact b

theorem Line.wait (h : Line x j p f) (e : ∀i,i<t → Border (frame x i) j (p+i)) :
    Line (frame x t) j (p+t) f := by
  intro k
  induction k generalizing j p f with
  | zero => simpa using h.head.wait e
  | succ k ih =>
    have r (u : Nat) (l : u<t) : Border (frame x u) (j-2472) (p+16+u) :=
      (h.head.wait (t:=u) (fun i v => e i (by omega))).exposed.rephase (by omega)
    rw [show j-2472*↑(k+1:Nat)=j-2472-2472*↑k by omega,
      show p+t+16*(k+1)=p+16+t+16*k by omega]
    exact ih h.tail r

theorem Line.safe (h : Line x j p f) (i : Int) (l : j≤i) (u : Bool) :
    Line (put x i u) j p f := by
  intro n b v
  rw [put,if_neg (by omega)]
  exact h n b v

theorem Running.step (h : Running x j a f) :
    Running (frame x 1854) (j-2472) (op a (f 0)) (tail f) := by
  obtain ⟨g,z⟩ := h.1.step h.2.head
  exact ⟨g,(h.2.tail.wait z).phase (by decide)⟩

theorem Running.force (h : Running x j a f) (u : Bool) :
    Running (frame (Force x j u) 949) (j-2472) (op a u) (tail f) := by
  obtain ⟨g,z⟩ := h.1.arrive h.2.head
  obtain ⟨e,w⟩ := g.send u
  have q := (h.2.tail.wait z).safe (j-1210) (by omega) u
  exact ⟨e,(q.wait w).phase (by decide)⟩

theorem Running.later (h : Running x j a f) (n : Nat) :
    Running (frame x (1854*n)) (j-2472*↑n) (eval a f n) (fun i => f (i+n)) := by
  induction n with
  | zero => simpa [Ruler.origin,eval] using h
  | succ n ih =>
    have e := ih.step
    rw [←Ruler.add,Nat.zero_add] at e
    rw [Nat.mul_succ,eval,show j-2472*↑(n+1:Nat)=j-2472*↑n-2472 by omega]
    rw [show tail (fun i => f (i+n))=(fun i => f (i+(n+1))) by
      funext i;rw [tail,show i+1+n=i+(n+1) by omega]] at e
    exact e

theorem Running.raw (h : Running x j a f) (n : Nat) :
    run x (1854*n) (j-618*↑n)=eval a f n ∧
    run x (1854*n+905) (j-618*↑n-305)=f n ∧
    run x (1854*(n+1)) (j-618*↑(n+1:Nat)) =
      (!(run x (1854*n) (j-618*↑n) && run x (1854*n+905) (j-618*↑n-305))) := by
  have e (r : Nat) : run x (1854*r) (j-618*↑r)=eval a f r := by
    have z := (h.later r).1.raw
    rwa [frame,show j-2472*↑r+↑(1854*r:Nat)=j-618*↑r by omega] at z
  have z := ((h.later n).1.arrive (h.later n).2.head).1.raw
  rw [←Ruler.add,frame,Nat.zero_add,
    show j-2472*↑n-1210+↑(1854*n+905:Nat)=j-618*↑n-305 by omega] at z
  exact ⟨e n,z,by rw [e (n+1),e n,z,eval,op]⟩

def header (a : Bool) (v : Bits) : Bits
  | 0 => false
  | 1 => !a
  | i+2 => v i

def lane (x : Row) (v : Bits) : Row := fun i =>
  if i<837 then
    let n := (836-i).toNat/2472
    (slab (v n) (24+16*n)).testBit (2471-(836-i).toNat%2472)
  else x i

def machine (f g : Bits) (a : Bool) (v : Bits) :=
  lane (Rotor.Gate.computer f g) (header a v)

theorem installed (x : Row) (v : Bits) : Line (lane x v) 837 24 v := by
  intro k i l
  let z := (836-(837-2472*(k:Int)-2472+↑i)).toNat
  have b : z/2472=k ∧ 2471-z%2472=i := by unfold z;omega
  rw [lane,if_pos (by omega)]
  dsimp only
  rw [b.1,b.2]

theorem upper (x : Row) (v : Bits) (t : Nat) (i : Int) (l : 837≤i) :
    frame (lane x v) t i=frame x t i := by
  apply Ruler.same (a:=837) _ _ _ l
  intro j u
  exact if_neg (by omega)

theorem active (a : Bool) (v : Bits) (h : Initial f g k) :
    Running (frame (machine f g a v) (start k+3708)) (-4107) a v := by
  have e := (Rotor.Gate.chosen h).2
  have w : Running (frame (machine f g a v) (start k)) 837 false (header a v) := by
    refine ⟨⟨fun i l => False.elim (Nat.not_lt_zero _ l),?_,by decide⟩,?_⟩
    · rw [show lag false=0 by rfl,Ruler.origin]
      intro i l
      rw [machine,upper _ _ _ _ (by omega)]
      exact e.2.1 i l
    apply Line.phase (p:=24+start k) _ (by unfold start;omega)
    apply (installed _ _).wait
    intro t l
    obtain ⟨q,s,r⟩ := e.1 t l
    refine ⟨q,?_,r⟩
    intro i z
    rw [upper _ _ _ _ (by omega)]
    exact s i z
  have b := w.step.step
  rw [←Ruler.add,←Ruler.add,show start k+1854+1854=start k+3708 by omega] at b
  have q : op (op false (header a v 0)) (tail (header a v) 0)=a := by cases a <;> rfl
  rw [q] at b
  exact b

theorem resting (a : Bool) (v : Bits) (h : ∀i,(f i && g i)=false) (t : Nat) :
    Line (frame (machine f g a v) t) 837 (24+t) (header a v) := by
  apply (installed _ _).wait
  intro r l
  obtain ⟨q,s,e⟩ := (Rotor.Gate.absent h t).2 r l
  refine ⟨q,?_,e⟩
  intro i z
  rw [upper _ _ _ _ (by omega)]
  exact s i z

/-- Absolute positions on the single unmodified trajectory, even beyond
any finite prefix of the supplied tape. -/
theorem trace (a : Bool) (v : Bits) (h : Initial f g k) (n : Nat) :
    let x := machine f g a v
    let t := 9766+3060*k+1854*n
    let i : Int := 5659+3060*↑k-618*↑n
    run x t i=eval a v n ∧ run x (t+905) (i-305)=v n ∧
      run x (t+1854) (i-618)=(!(run x t i && run x (t+905) (i-305))) := by
  let y := machine f g a v
  have b (r : Nat) : run y (9766+3060*k+1854*r) (5659+3060*↑k-618*↑r)=eval a v r := by
    have z := ((active a v h).later r).1.raw
    rw [←Ruler.add,frame] at z
    rw [show 9766+3060*k+1854*r=start k+3708+1854*r by unfold start;omega,
      show 5659+3060*↑k-618*↑r=(-4107:Int)-2472*↑r+↑(start k+3708+1854*r:Nat) by
        unfold start;omega]
    exact z
  have s := (active a v h).later n
  have z := (s.1.arrive s.2.head).1.raw
  rw [←Ruler.add,←Ruler.add,frame,Nat.zero_add,
    show start k+3708+(1854*n+905)=9766+3060*k+1854*n+905 by unfold start;omega,
    show (-4107:Int)-2472*↑n-1210+↑(9766+3060*k+1854*n+905:Nat)=5659+3060*↑k-618*↑n-305 by omega] at z
  dsimp only
  refine ⟨b n,z,?_⟩
  have u := b (n+1)
  rw [show 9766+3060*k+1854*(n+1)=9766+3060*k+1854*n+1854 by omega,
    show (5659:Int)+3060*↑k-618*↑(n+1:Nat)=5659+3060*↑k-618*↑n-618 by omega,eval,op] at u
  rw [z]
  exact u.trans (by rw [←b n])

end Rule30.HiddenFollow.Phase.Nand
