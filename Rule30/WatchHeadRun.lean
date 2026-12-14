import Rule30.WatchHeadCharge

/-!
All gate delays and all bits may differ within one train. The NOR
cell supplies the high register. The fixed transfer writes a new raw
operand after exactly 566 more ticks.
-/
namespace Rule30.Watched.Control.Motion.Head.Gap

open FeedRail Vault

structure Command where
  delay : Nat
  bit : Bool
  deriving DecidableEq, Repr

def Command.gap (c : Command) := 2*c.delay+1
def Command.block (c : Command) := (head c.gap c.bit).next charge
def Command.eval (c : Command) (b : Bool) := !(c.bit || b)

theorem Command.size (c : Command) :
    c.block.steps=2*c.delay+568 ∧ c.block.span=2*c.delay+231 := by
  change c.gap+1+566=_ ∧ c.gap+1+229=_
  unfold gap
  omega

set_option maxRecDepth 7000

theorem edge_kept (x : Nat) : (charge.update x).testBit 0=x.testBit 0 := (correct x).2

def drive : Drive Command where
  meaning := Command.eval
  shape x b := x.testBit 0=b
  cell := 0
  literal b z := pair b z
  act := Command.block
  valid b z := (pair_bits b z).1
  value h := h
  pos f := by rw [f.size.2];omega
  ok := by
    intro x b h f
    refine ⟨⟨trivial,trivial⟩,?_⟩
    subst b
    exact (edge_kept _).trans (nor f.gap f.bit x)

def Record (z : Row) (c : Command) (b : Bool) :=
  let n := c.gap
  let y := frame z (n+1) (n+1)
  let a := frame y 180 97
  let v := frame y 560 229
  let w := frame z c.block.steps c.block.span
  channel z n ∧ z (far n)=true ∧ z 0=c.bit ∧ z 1=b ∧
  (∀ t≤n,let u := frame z t t
    channel u (n-t) ∧ u (far (n-t))=z (far n) ∧ u 0=z 0 ∧
      (u 0 || u 1)=(z 0 || z 1)) ∧
  y 1=(!(z 0 || z 1)) ∧ a 4=true ∧ a 36=(!y 1) ∧ v 4=(!a 36) ∧ w 1=v 4

theorem record (c : Command) (p : Rail) (x : Nat) :
    Record (build (c.block.route p) x) c (x.testBit 0) := by
  let z := build (c.block.route p) x
  let n := c.gap
  obtain ⟨h,k,g,v⟩ := ready n c.bit (charge.route p) x
  have d : frame z (n+1) (n+1)=build (charge.route p) (update n c.bit x) := done _ _ _ _
  have e : frame z c.block.steps c.block.span=
      frame (frame z (n+1) (n+1)) 566 229 := (frames _ _ _ _ _).symm
  have q : frame z (n+1) (n+1) 1=(!(z 0 || z 1)) := by
    rw [formula (z:=z) h]
    change z (far n)=true at k
    rw [k,localRule,Bool.true_xor]
  refine ⟨h,k,g,v,waits h,q,?_⟩
  change let y := frame z (n+1) (n+1)
         let a := frame y 180 97
         let u := frame y 560 229
         a 4=true ∧ a 36=(!y 1) ∧ u 4=(!a 36) ∧ frame z c.block.steps c.block.span 1=u 4
  rw [e,d]
  exact returned _ _

theorem every (x : Nat) (us vs : List Command) (c : Command) (k : Nat) :
    let cs := us++c::vs
    let m := drive.text cs
    let a := drive.text us
    let z := frame (drive.forever cs x) (k*m.steps+a.steps) (k*m.span+a.span)
    Record z c (Head.compute (us.map Command.eval)
      (repeatValue (cs.map Command.eval) (x.testBit 0) k)) := by
  have h : drive.shape x (x.testBit 0) := rfl
  obtain ⟨y,u,e⟩ := Drive.visit h us vs c k
  dsimp only at e ⊢
  rw [e]
  have r := record c ((drive.text vs).route (drive.text (us++c::vs)).loop) y
  change y.testBit 0=_ at u
  rw [u] at r
  exact r

end Rule30.Watched.Control.Motion.Head.Gap
