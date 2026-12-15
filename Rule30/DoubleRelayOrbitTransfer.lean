import Rule30.DoubleRelayOrbitCarry

/-!
Transfer from any one written digit to the next. On the actual orbit
the receiving toggle is the written value up to fixed polarity.
Exchanging the finite source block leaves the target alone and then
reverses that toggle after one inter-visit gap.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Rig
open Ruler Arithmetic

variable (c : Rig)

def band (i m : Nat) :=
  frame (c.phase (2^i*m)) (c.arrival i+delay (c.side i))
def target (i m : Nat) := c.band i m (c.tap (i+1))
def polarity (i : Nat) := c.target i 0 ^^ c.target i 1 ^^ c.q
def exchange (i m : Nat) : Row := fun j =>
  if c.tap (i+1)<j ∧ j≤c.tap i then c.band i (m+1) j else c.band i m j

theorem switchPhase (i n : Nat) :
    Rightmost (c.phase (n+2^i)) (c.phase n) (c.tap i) := by
  have idOk : Unitriangular id := fun _ _ _ _ => rfl
  have v := c.clock.flip idOk n i
  simp only [Odometer.Clock.sample,id,state,read] at v
  refine ⟨?_,?_⟩
  · rw [tap,v];simp
  intro j hj
  by_cases h : j<0
  · have z := c.clock.same idOk n i (-1-j).toNat (by unfold tap loc at hj;omega)
    simp only [id,state,read,show loc (-1-j).toNat=j by unfold loc;omega] at z
    exact z
  rw [c.east _ _ (by omega),c.east _ _ (by omega)]

theorem transferTime (i m : Nat) :
    frame (c.band i m) (c.gap i)=c.band i (m+1) := by
  unfold band phase gap
  rw [←Ruler.add,←Ruler.add,←Ruler.add,Nat.mul_succ,Nat.mul_add c.p]
  rw [Nat.add_comm (c.arrival i+delay (c.side i)) (c.p*2^i),←Nat.add_assoc]

theorem atWrite (i m : Nat) :
    c.band i m (c.tap i)=A (c.result i m) := by
  rw [A,result,c.physical,Int.zero_add,band,phase,←Ruler.add,Nat.add_assoc]

theorem one (i m : Nat) :
    Rightmost (c.band i (m+1)) (c.band i m) (c.tap i) := by
  rw [band,band,Nat.mul_succ]
  exact Ruler.front (c.switchPhase i (2^i*m)) _

theorem two (i m : Nat) :
    Rightmost (c.band i (m+2)) (c.band i m) (c.tap (i+1)) := by
  rw [band,band,Nat.mul_add,←Nat.pow_succ]
  exact Ruler.front (c.switchPhase (i+1) (2^i*m)) _

private theorem targetChange (i m : Nat) :
    (c.target i m ^^ c.target i (m+1))=
    (c.target i 0 ^^ c.target i 1 ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have v : c.target i (m+2)≠c.target i m := (c.two i m).1
    have p : decide ((m+1)%2=1)=(!decide (m%2=1)) := by
      by_cases e : m%2=1
      · simp [e,show ¬(m+1)%2=1 by omega]
      simp [e,show (m+1)%2=1 by omega]
    rw [p]
    exact (show ∀ a b c x y q : Bool, c≠a → (a ^^ b)=(x ^^ y ^^ q) →
      (b ^^ c)=(x ^^ y ^^ !q) by decide) _ _ _ _ _ _ v ih

theorem transfer (i m : Nat) :
    c.target i (m+1)=(c.target i m ^^ (c.polarity i ^^ c.out (2^i*m) i)) := by
  rw [polarity,c.update]
  exact (show ∀ a b x y q t : Bool, (a ^^ b)=(x ^^ y ^^ t) →
    b=(a ^^ ((x ^^ y ^^ q) ^^ (t ^^ q))) by decide) _ _ _ _ _ _ (c.targetChange i m)

theorem block (i m : Nat) :
    (∀ j, j≤c.tap (i+1) ∨ c.tap i<j → c.exchange i m j=c.band i m j) ∧
    c.exchange i m (c.tap i)≠A (c.result i m) ∧
    frame (c.exchange i m) (c.gap i) (c.tap (i+1))=(!c.target i (m+1)) := by
  have r := c.one i m
  have u := c.two i m
  have ord := (c.range i).2.2
  have same (j : Int) (hj : c.tap (i+1)<j) : c.exchange i m j=c.band i (m+1) j := by
    rw [exchange]
    split
    · rfl
    exact (r.2 _ (by omega)).symm
  have f := Routing.Op.edge (c.exchange i m) (c.band i (m+1)) (c.gap i)
    (c.tap (i+1)+↑(c.gap i)) (fun j hj => same _ (by omega))
  rw [Int.add_sub_cancel] at f
  change (frame (c.exchange i m) (c.gap i) (c.tap (i+1)) ^^
    frame (c.band i (m+1)) (c.gap i) (c.tap (i+1)))=_ at f
  have free (j : Int) (h : j≤c.tap (i+1) ∨ c.tap i<j) :
      c.exchange i m j=c.band i m j := by rw [exchange,if_neg (by omega)]
  rw [c.transferTime,free _ (by omega)] at f
  refine ⟨free,by rw [same _ ord,←c.atWrite];exact r.1,?_⟩
  exact (show ∀ a b c d : Bool, (a ^^ b)=(c ^^ d) → b≠c → a=(!d) by decide) _ _ _ _ f u.1

end Rule30.Two.SignedRelay.Restore.Orbit.Rig
