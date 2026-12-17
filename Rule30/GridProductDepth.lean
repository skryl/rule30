import Rule30.GridProductLiteral

/-!
Compare two experiments at the identical port and final date. In
one, every variable is a literal input. In the other, two controls
are set directly at consecutive ticks and the remaining variables
stay on the original tape. Both tests give full degree of unbounded
order at a linear observation time. At other phases they can differ.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Transit.Integrals (cube pascal)

/-- Two unmodified neighboring tape inputs give all four distinct
ordered pairs at the two handoff ticks. -/
theorem distinguishes (m : Nat) (p : Data) (w : Digits) (d : Nat) (a b u v : Bool) :
    let t := beginTime m+d+1
    (literalRead m p d t a b w=literalRead m p d t u v w ∧
      literalRead m p d (t+1) a b w=literalRead m p d (t+1) u v w) ↔
    a=u ∧ b=v := by
  constructor
  · rintro ⟨e,f⟩
    have q : a=u := by
      by_cases c : a=u
      · exact c
      have g : Wire.Head.differs (letters w d a b) (letters w d u v) d := by
        refine ⟨by simpa [letters] using c,?_⟩
        intro i l
        simp [letters,show i≠d by omega,show i≠d+1 by omega]
      exact False.elim ((Wire.Stream.every m p g).2.1 e)
    subst u
    refine ⟨rfl,?_⟩
    by_cases c : b=v
    · exact c
    have g : Wire.Head.differs (letters w d a b) (letters w d a v) (d+1) := by
      refine ⟨by simpa [letters] using c,?_⟩
      intro i l
      simp [letters,show i≠d+1 by omega]
    have r := (Wire.Stream.every m p g).2.1
    rw [←Nat.add_assoc] at r
    exact False.elim (r f)
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem bit (h t : Nat) :
    pascal (2^h) (t+2^(h+1))=t.testBit h := by
  have p := Nat.two_pow_pos h
  rw [Transit.Integrals.binary,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,
    Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,Nat.add_div_right _ p,Nat.add_div_right _ p]
  rw [show (t/2^h+1+1)%2=t/2^h%2 by omega]

theorem literal_degree (m : Nat) (p : Data) (d h : Nat) (w : Digits) :
    let t := beginTime m+d+1
    cube (d+2) (2^h-1) (literalSum m p d (t+2^(h+1))) w=t.testBit h := by
  have z := Nat.two_pow_pos h
  dsimp only
  rw [absolute m p d _ _ (by rw [Nat.pow_succ];omega),show 2^h-1+1=2^h by omega,bit]

/-- Zero mixed difference for the literal experiment does not rule
out causal use of both generated cells. -/
theorem cancellation (m : Nat) (p : Data) (d h : Nat) (w : Digits)
    (l : beginTime m+d+1<2^h) :
    let t := beginTime m+d+1
    cube (d+2) (2^h-1) (literalSum m p d (t+2^(h+1))) w=false ∧
      cube (d+2) (2^h-1) (sum4 m p (d+1) (2^(h+1)-1)) w=true :=
  ⟨(literal_degree m p d h w).trans (Nat.testBit_lt_two_pow l),full_degree m p (d+1) h w⟩

theorem matched (m : Nat) (p : Data) (j h : Nat) (w : Digits) (e : 0<j) :
    let d := 2*j-1
    let n := tick m (j+2^h)
    cube (d+2) (2^h-1) (literalSum m p d n) w=(tick m j).testBit h ∧
    cube (d+2) (2^h-1) (sum4 m p (2*j) (2^(h+1)-1)) w=true ∧
    reads m p (2*j) (2^(h+1)-1) (view m p w (2*j) 1) (view m p w (2*j+1) 1) w=
      sample m p w (j+2^h) := by
  have g := literal_degree m p (2*j-1) h w
  dsimp only at g
  rw [show beginTime m+(2*j-1)+1=tick m j by unfold tick;omega,
    show tick m j+2^(h+1)=tick m (j+2^h) by unfold tick;rw [Nat.pow_succ];omega] at g
  refine ⟨g,?_,actual_pair _ _ _ _ _⟩
  rw [show 2*j-1+2=2*j+1 by omega]
  exact full_degree _ _ _ _ _

def block (m h : Nat) := (2^h+1-beginTime m)/2

theorem slot (m h : Nat) (l : beginTime m<2^h) :
    0<block m h ∧ tick m (block m h)=2^h+1 ∧
      tick m (block m h+2^h)=3*2^h+1 := by
  unfold tick block
  have f : beginTime m%2=1 := by unfold beginTime Wire.Peres.index;omega
  have g : 2^h%2=0 := by
    cases h with
    | zero => unfold beginTime at l;rw [Nat.pow_zero] at l;omega
    | succ h => rw [Nat.pow_succ];omega
  omega

/-- Both experiments involve 2^h+1 variables and produce a mixed
difference of one at the fixed site 1 on tick 3*2^h+1. Input payload,
distance, earlier tape and later tape are all arbitrary. -/
theorem depth (m : Nat) (p : Data) (w : Digits) (h : Nat) (l : beginTime m<2^h) :
    let j := block m h
    let d := 2*j-1
    cube (d+2) (2^h-1) (literalSum m p d (3*2^h+1)) w=true ∧
      cube (d+2) (2^h-1) (sum4 m p (2*j) (2^(h+1)-1)) w=true ∧
      sample m p w (j+2^h)=run (install m p w) (3*2^h+1) 1 := by
  obtain ⟨e,f,g⟩ := slot m h l
  have q := matched m p (block m h) h w e
  dsimp only at q
  have r : 1<2^h := by unfold beginTime at l;omega
  have a : (2^h+1)/2^h=1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [f,g,Nat.testBit_to_div_mod,a] at q
  refine ⟨q.1,q.2.1,?_⟩
  rw [sample,g]

end Rule30.Grid.Product
