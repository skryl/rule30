import Rule30.Quad.DuplexPrepare

/-!
One instruction takes twenty-two ticks. At tick eleven the two operands
are the literal stored bit and a command from the preceding instruction.
The receiver takes the result on its own tick eleven.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Glider
open Glider.Courier (Below)

def initial (q : Bool) (w : List Op) : Row := fun k =>
  if k<0 then prepare 0 w k else (header (base false) q).testBit k.toNat

def instr (w : List Op) (k : Nat) := head (w.drop k)

def cue (w : List Op) (q : Bool) : Nat → Bool
  | 0 => q
  | k+1 => eval (instr w k).f (instr w k).d (cue w q k)

def polarity (w : List Op) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => (code (instr w k).f).bias

def cursor (j : Int) (k : Nat) := j-36*↑k

structure Machine (x : Row) (j : Int) (b q : Bool) (w : List Op) : Prop where
  port : Header x j (base b) (q ^^ b)
  ready : Below x (prepare j w) j

structure Hub (x : Row) (j : Int) (d q : Bool) (w : List Op) : Prop where
  active : Active x j (head w).f d q
  ready : Below x (half j w) (j-18)

variable {x y : Row} {j : Int} {b d q u v : Bool} {w : List Op}

theorem start (q : Bool) (w : List Op) : Machine (initial q w) 0 false q w := by
  constructor
  · rw [Bool.xor_false]
    intro i hi
    rw [initial,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro k hk
  rw [initial,if_pos hk]

theorem Machine.first (h : Machine x j b q w) : First x j b (head w).f (head w).d q :=
  ⟨h.port,(prepared j w).read h.ready⟩

theorem Hub.second (h : Hub x j d q w) : Second x j (head w).f d q :=
  ⟨h.active,(prepared_half j w).read h.ready⟩

/-- Change the first complement or the control bit being delivered.
The half-instruction at each remaining site is still prepared. -/
theorem Machine.substitute (h : Machine x j b q w)
    (e : ∀ lo,Changes (frame x 2) y j u v lo) :
    Hub (frame y 9) j ((head w).d ^^ u) (q ^^ v) w := by
  refine ⟨h.first.substitute (e _),?_⟩
  intro k hk
  exact (h.first.shield e k hk).trans ((prepared j w).pass h.ready h.first.rim k hk)

theorem Machine.wait (h : Machine x j b q w) :
    Hub (frame x 11) j (head w).d q w := by
  have a := h.substitute (unchanged _ _)
  rwa [←add,Bool.xor_false,Bool.xor_false] at a

/-- Changing the second write to E has the effect of changing the
second input to the selected Boolean function. -/
theorem Hub.substitute (h : Hub x j d q w)
    (e : ∀ lo,Changes (frame x 2) y (j-18) false v lo) :
    Machine (frame y 9) (j-36) (code (head w).f).bias
      (eval (head w).f d (q ^^ v)) (w.drop 1) := by
  refine ⟨h.second.substitute (e _),?_⟩
  intro k hk
  have l : k<j-18-18 := by omega
  exact (late e k l).trans ((prepared_half j w).pass h.ready h.active.rim k l)

theorem Hub.next (h : Hub x j d q w) :
    Machine (frame x 11) (j-36) (code (head w).f).bias
      (eval (head w).f d q) (w.drop 1) := by
  have a := h.substitute (unchanged _ _)
  rwa [←add,Bool.xor_false] at a

theorem Machine.next (h : Machine x j b q w) :
    Machine (frame x 22) (j-36) (code (head w).f).bias
      (eval (head w).f (head w).d q) (w.drop 1) := by
  have a := h.wait.next
  rwa [←add] at a

theorem Machine.run (h : Machine x j b q w) (n : Nat) :
    Machine (frame x (22*n)) (cursor j n) (polarity w b n) (cue w q n) (w.drop n) := by
  induction n with
  | zero => simpa [origin,cursor,polarity,cue] using h
  | succ n ih =>
    have a := ih.next
    rw [List.drop_drop] at a
    rw [Nat.mul_succ,add,cue,polarity,
      show cursor j (n+1)=cursor j n-36 by unfold cursor;omega]
    exact a

theorem Machine.handoff (h : Machine x j b q w) :
    let f := (head w).f
    let e := (code f).e
    let D := frame x 2 (j-2)
    let E := frame x 13 (j-4)
    D=(head w).d ∧ frame x 2 (j-4)=e ∧
    frame x 11 (j-2)=D ∧ frame x 11 (j-4)=e ∧ frame x 11 j=q ∧
    frame x 13 (j-2)=(D ^^ !q) ∧ E=(e ^^ q) ∧
    frame x 33 (j-36)=eval f D (E ^^ e) := by
  have r := h.wait.active
  have a := r.write
  have c := h.next.wait.active.bits.1
  rw [←add] at a c
  dsimp only
  rw [h.first.write.1,show (13:Nat)=11+2 by decide,a.2]
  have e : ((code (head w).f).e ^^ q ^^ (code (head w).f).e)=q := by
    simp [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  rw [e]
  exact ⟨rfl,h.first.write.2,r.data.2.1,r.data.2.2.2,r.bits.1,a.1,rfl,c⟩

end Rule30.Quad.Duplex
