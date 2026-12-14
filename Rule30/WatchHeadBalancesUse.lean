import Rule30.WatchHeadBalancesIndependent

/-!
Two successive parity writes reach one comparison. Incrementing
either input alone exchanges the subsequent XOR action. All five
physical register positions recur on their original rays.
-/
namespace Rule30.HeadBalances
open Ruler (frame)
open PhaseReader (atSite)
open HeadSplit (odd)

variable {x : Row} {s : Counts} {v : Bits}

theorem Port.two (h : Port x v) (q : v.q=false) :
    let y := frame x 512
    let z := frame y 512
    let r := frame z 512
    y (-14)=(!x (-14)) ∧ y (-15)=x (-15) ∧
    z (-14)=y (-14) ∧ z (-15)=(!y (-15)) ∧
    r (-16)=(z (-16) ^^ (y (-14) == z (-15))) := by
  have a := h.read
  have b := h.step.read
  have c := h.step.step.read
  have d := h.step.step.step.read
  dsimp only
  rw [a.2.1,a.2.2.1,b.2.1,b.2.2.1,c.2.1,c.2.2.1,c.2.2.2.1,d.2.2.2.1]
  simp [Bits.step,branch,q]

def comparison (x : Row) (s : Counts) :=
  let w := frame (atSite x s.right) 1024
  frame w 512 (-16) ^^ w (-16)

theorem Holds.compare (h : Holds x s) (q : s.q=false) :
    comparison x s = (odd (s.a+1) == odd (s.b+1)) := by
  have t := (Form.port h).two q
  dsimp only at t
  have r := t.2.2.2.2
  rw [t.1,t.2.2.2.1,t.2.1,(Form.port h).read.2.1,(Form.port h).read.2.2.1] at r
  rw [comparison,show 1024=512+512 by decide,Ruler.add,r]
  simp [Counts.bits,HeadSplit.parity,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem Holds.sensitive (h : Holds x s) (q : s.q=false) :
    comparison (extendA x s 1) (s.addA 1) = (!comparison x s) ∧
    comparison (extendB x s 1) (s.addB 1) = (!comparison x s) := by
  rw [(h.addA 1).compare q,(h.addB 1).compare q,h.compare q]
  simp only [Counts.addA,Counts.addB,HeadSplit.parity]
  cases odd s.a <;> cases odd s.b <;> decide

theorem Holds.read_again (h : Holds x s) (q : s.q=false) (m : Nat) :
    let t := 1024*m
    let u := s.iterate (2*m)
    let y := run x t
    let z := run y 1024
    let a := observe z u.next.next.left (u.next.next.right+5)
    comparison y u=(odd a.a == odd a.b) ∧
    a.a=s.a+m+1 ∧ a.b=s.b+m+1 := by
  let u := s.iterate (2*m)
  have h' : Holds (run x (1024*m)) u := by
    rw [show 1024*m=512*(2*m) by omega]
    exact h.always _
  have p := h'.advance.advance.read.2.2
  rw [←run_add] at p
  change observe (run (run x (1024*m)) 1024) u.next.next.left
    (u.next.next.right+5) = u.next.next at p
  have g := s.together m
  have f : u.q=false := g.2.2.1.trans q
  dsimp only
  rw [p,u.grow.1,u.grow.2.1,h'.compare f]
  exact ⟨rfl,by rw [g.1],by rw [g.2.1]⟩

/-- After four operations the initial order and both initial parities
jointly decide whether W changes. The amounts have each risen by two. -/
theorem Port.four (h : Port x v) :
    let y := frame x 2048
    y (-13)=v.q ∧ y (-14)=v.a ∧ y (-15)=v.b ∧ y (-16)=v.u ∧
    y (-17)=(v.w ^^ !(v.q ^^ v.a ^^ v.b)) := by
  have a (r : Bits) : chain r 4 =
      {r with w:= r.w ^^ !(r.q ^^ r.a ^^ r.b)} := by
    rcases r with ⟨q,a,b,u,w⟩
    revert q a b u w
    decide +kernel
  have c := h.repeat 4
  rw [a] at c
  exact c.read

theorem Holds.stored (h : Holds x s) (m : Nat) :
    let j := s.right-17+2048*m
    let t := 2048*m
    run x (t+2048) (j+2048) = (run x t j ^^ !(s.q ^^ odd s.a ^^ odd s.b)) := by
  let v := s.iterate (2*(2*m))
  have a : Holds (run x (2048*m)) v := by
    rw [show 2048*m=512*(2*(2*m)) by omega]
    exact h.always _
  have u := (Form.port a).four.2.2.2.2
  have t := s.together (2*m)
  have b : v.right=s.right+2048*m := by
    have g : v.b=s.b+2*m := t.2.1
    have q : v.q=s.q := t.2.2.1
    have p : v.half=s.half := t.2.2.2
    rw [Counts.right,Counts.right,g,q,p,measure,measure]
    omega
  have c : v.bits.q=s.q := t.2.2.1
  have d : v.bits.a=odd s.a := by
    rw [Counts.bits,show v.a=s.a+2*m from t.1]
    simp [odd]
  have e : v.bits.b=odd s.b := by
    rw [Counts.bits,show v.b=s.b+2*m from t.2.1]
    simp [odd]
  rw [frame,PhaseReader.shift,←run_add,c,d,e,←(Form.port a).read.2.2.2.2,atSite,b] at u
  dsimp only
  rw [show s.right+2048*↑m+(-17+↑(2048:Nat))=s.right-17+2048*↑m+2048 by omega,
    show s.right+2048*↑m+ -17=s.right-17+2048*↑m by omega] at u
  exact u

end Rule30.HeadBalances
