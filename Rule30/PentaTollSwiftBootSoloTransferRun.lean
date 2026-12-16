import Rule30.PentaTollSwiftBootSoloTransferFIFO

/-! A complete run of the CM2 loop incY, decX 0. Each transfer
takes the same number of receiver turns. The zero branch is
visible as the first two consecutive high samples at site 3.
No observer needs the width of the input to recognize the pair. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def program : Two.CM.Table := [.incY,.decX 0]
def stage (a b : Nat) : Two.CM.State := ⟨0,a,b⟩

theorem source (a b k : Nat) (l : k≤a) :
    iterateSource (Two.CM.next program) (stage a b) (2*k)=stage (a-k) (b+k) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show 2*(k+1)=2+2*k by omega,Two.Quotient.compose,
        show iterateSource (Two.CM.next program) (stage (a+1) b) 2=stage a (b+1) from rfl,
        ih a (b+1) (by omega),Nat.succ_sub_succ_eq_sub,show b+1+k=b+(k+1) by omega]

theorem final (a b : Nat) :
    iterateSource (Two.CM.next program) (stage a b) (2*a+2)=⟨2,0,b+a+1⟩ ∧
      ∀i,i<2*a+2 → ¬Two.CM.finished program
        (iterateSource (Two.CM.next program) (stage a b) i) := by
  constructor
  · rw [Two.Quotient.compose,source a b a (by omega),Nat.sub_self];rfl
  intro i l
  by_cases f : i%2=0
  · rw [show i=2*(i/2) by omega,source a b _ (by omega)]
    exact Nat.not_succ_le_zero 1
  rw [show i=2*(i/2)+1 by omega,Two.Quotient.compose,source a b _ (by omega)]
  exact Nat.not_succ_le_self 1

variable {x : Row} {j a b : Nat}

theorem Ordered.snapshot (h : Live x) (t : q x j=false) (v : Ordered x j a b)
    (k : Nat) (l : k≤a) :
    pending x j (word a b) (width a b*k)=word (a-k) (b+k) := by
  induction k generalizing j a b with
  | zero => simp [pending]
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨f,g⟩ := (ordered h t).mp v
      have u := ih f.reset g (by omega)
      rw [←length] at u
      rw [Nat.mul_succ,Nat.add_comm _ (width (a+1) b),compose,update h t f,
        u,Nat.succ_sub_succ_eq_sub,show b+1+k=b+(k+1) by omega]

theorem Ordered.first (h : Live x) (t : q x j=false) (v : Ordered x j a b) :
    alarm x (j+width a b*a)=true ∧ ∀i,i<width a b*a → alarm x (j+i)=false := by
  induction a generalizing j b with
  | zero =>
    obtain ⟨f,g⟩ := (terminal _ _ _).mp v
    rw [Nat.mul_zero,Nat.add_zero]
    refine ⟨?_,fun _ l=>by omega⟩
    rw [alarm,(h.1 j).2.2,(h.1 (j+1)).2.2,Down.next,t,f,g]
    rfl
  | succ a ih =>
    obtain ⟨f,g⟩ := (ordered h t).mp v
    obtain ⟨u,z⟩ := ih f.reset g
    rw [←length] at u z
    rw [Nat.mul_succ]
    constructor
    · rw [show j+(width (a+1) b*a+width (a+1) b)=
        j+width (a+1) b+width (a+1) b*a by omega]
      exact u
    intro i l
    by_cases r : i<width (a+1) b
    · exact f.clear h i r
    rw [show j+i=j+width (a+1) b+(i-width (a+1) b) by omega]
    exact z _ (by omega)

theorem physical (c : Bool) (w : List Bool) (a b : Nat)
    (v : Ordered (Down.control.raw c w) 0 a b) :
    let x := Down.control.raw c w
    let endAt := width a b*a
    (∀k,k≤a →
      let s := iterateSource (Two.CM.next program) (stage a b) (2*k)
      s.pc=0 ∧ pending x 0 (word a b) (width a b*k)=word s.x s.y) ∧
    (run x (69537*endAt+348) 3 && run x (69537*(endAt+1)+348) 3)=true ∧
    ∀i,i<endAt → (run x (69537*i+348) 3 && run x (69537*(i+1)+348) 3)=false := by
  have h := live c w
  have t := v.first h (Down.initial _)
  simp only [Nat.zero_add] at t
  refine ⟨?_,t⟩
  intro k l
  dsimp only
  rw [source a b k l]
  exact ⟨rfl,v.snapshot h (Down.initial _) k l⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
