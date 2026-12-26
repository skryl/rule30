import Rule30.SuccinctWestPacket

/-! Each first write participates in the second gate. After two
rounds the source is restored and the product has reached the next
bit. The same seven sites in the moving frame may be reused. -/
namespace Rule30.Succinct.West.Wave.Packet
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] Rule30.run

variable {x : Row} {o : Int} {u v r f g : Bool}

theorem pins (h : Holds x o u v r f g) :
    x o=g ∧ x (o+1)=f ∧ x (o+2)=u ∧ x (o+3)=v ∧
      x (o+4)=r ∧ x (o+5)=u ∧ x (o+6)=false := by
  have e : ∀u v r f g : Bool,
      (data u v r f g).testBit 0=g ∧ (data u v r f g).testBit 1=f ∧
      (data u v r f g).testBit 2=u ∧ (data u v r f g).testBit 3=v ∧
      (data u v r f g).testBit 4=r ∧ (data u v r f g).testBit 5=u ∧
      (data u v r f g).testBit 6=false := by decide +kernel
  have a := e u v r f g
  have z := (h.1 0 (by decide)).trans a.1
  rw [Int.natCast_zero,Int.add_zero] at z
  exact ⟨z,(h.1 1 (by decide)).trans a.2.1,
    (h.1 2 (by decide)).trans a.2.2.1,(h.1 3 (by decide)).trans a.2.2.2.1,
    (h.1 4 (by decide)).trans a.2.2.2.2.1,(h.1 5 (by decide)).trans a.2.2.2.2.2.1,
    (h.1 6 (by decide)).trans a.2.2.2.2.2.2⟩

theorem handoff (h : Holds x o u v r f g) :
    run x 536 (o+537)=result u v f ∧
    run x 1072 (o+1072)=second v r (run x 536 (o+537)) (run x 536 (o+536)) := by
  have a := pins (step h)
  have b := (pins (step (step h))).1
  rw [show o+536+1=o+537 by omega] at a
  rw [←run_add,show o+536+536=o+1072 by omega] at b
  exact ⟨a.2.1,by rw [a.1,a.2.1];exact b⟩

theorem twice (h : Holds x o u v r f g) :
    Holds (run x 1072) (o+1072) u v r f (result u v g) := by
  have a := step (step h)
  have b : result u v (result u v f)=f := by simp [result]
  have c : second v r (result u v f) (second v r f g)=result u v g := by
    simp [second,result,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
  rw [←run_add,show o+536+536=o+1072 by omega,b,c] at a
  exact a

theorem repeatFour (h : Holds x o u v r f g) (k : Nat) :
    Holds (run x (2144*k)) (o+↑(2144*k:Nat)) u v r f g := by
  induction k with
  | zero => rw [Nat.mul_zero,Int.natCast_zero,Int.add_zero,Rule30.run];exact h
  | succ k ih =>
    have a := twice (twice ih)
    have b : result u v (result u v g)=g := by simp [result]
    rw [←run_add,←run_add,show o+↑(2144*k:Nat)+1072+1072=o+↑(2144*(k+1):Nat) by omega,
      show 2144*k+1072+1072=2144*(k+1) by omega,b] at a
    exact a

def delay (k : Nat) := 2144*k+1072
def site (k : Nat) : Int := -↑(delay k)
def stock (i : Int) := supply (i-7)
def send (k : Nat) (u v r f g : Bool) : Row := fun i =>
  if site k≤i ∧ i<site k+7 then (data u v r f g).testBit (i-site k).toNat
  else stock i

theorem support (k : Nat) (i : Int) (l : i<site k ∨ site k+7≤i) :
    send k u v r f g i=stock i := if_neg (by omega)

theorem ready (k : Nat) (u v r f g : Bool) :
    Holds (send k u v r f g) (site k) u v r f g := by
  constructor
  · intro i l
    rw [send,if_pos (by omega),show (site k+↑i-site k).toNat=i by omega]
  intro i
  rw [support _ _ (by omega),stock,supply,pattern,pattern]
  change Barrier.blue.testBit (((3+(site k+7+↑i-7))%67).toNat)=
    Barrier.blue.testBit ((((3:Int)+↑i)%67).toNat)
  congr 2
  unfold site delay
  omega

theorem receive (k : Nat) (u v r f g : Bool) :
    Holds (run (send k u v r f g) (delay k)) 0 u v r f (result u v g) := by
  have a := twice (repeatFour (ready k u v r f g) k)
  rw [←run_add,show site k+↑(2144*k:Nat)+1072=0 by unfold site delay;omega] at a
  exact a

end Rule30.Succinct.West.Wave.Packet
