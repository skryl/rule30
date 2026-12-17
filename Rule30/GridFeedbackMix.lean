import Rule30.GridFeedbackPrefix

/-!
Use initial tape digits in place of the two physical inputs.
The data and the enable bit are both nonlinear in the old result
and the first fresh digit. Their XOR is visible at site 2 and is
affine in those two arguments and the second fresh digit.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input)
open Wire (Digits)
open Product (Same Mask applyGate)

theorem selected (k : Key) (s : Input) (w : Digits) (n : Nat) :
    ∃ b : Bool,∀ v : Digits, Same v w (2*n-1) →
      let x := turn k s v n
      let y := turn k s v (n+1)
      reuse y=((x 1 ^^ left (turn k s w n)) || (v (2*n) ^^ b)) := by
  let μ := left (turn k s w n)
  have ref : ∃ z : Digits, Same z w (2*n-1) ∧
      ∀ v,Same v w (2*n-1) → turn k s v n 1=μ → turn k s z n 1=μ := by
    by_cases e : ∃ z : Digits, Same z w (2*n-1) ∧ turn k s z n 1=μ
    · obtain ⟨z,g,f⟩ := e
      exact ⟨z,g,fun _ _ _ => f⟩
    exact ⟨w,fun _ _ => rfl,fun v g f => False.elim (e ⟨v,g,f⟩)⟩
  obtain ⟨z,p,r⟩ := ref
  refine ⟨z (2*n) ^^ turn k s z n 0 ^^ right (turn k s w n),fun v l => ?_⟩
  obtain ⟨a,b,_⟩ := fixed k s n l
  dsimp only
  rw [(runs k s v n).2.2.1,enable,a,b]
  by_cases h : turn k s v n 1=left (turn k s w n)
  · have u : Same v z (2*n-1) := fun i f => (l _ f).trans (p _ f).symm
    have d := (restored k s n u).mp (h.trans (r v l h).symm)
    have t := changes k s n d
    rw [show (2*↑n-↑(2*n:Nat):Int)=0 by omega] at t
    rw [t]
    simp only [Bool.xor_assoc]
  have g : (turn k s v n 1 ^^ left (turn k s w n))=true :=
    (show ∀ a b : Bool,a≠b → (a ^^ b)=true by decide) _ _ h
  simp only [g,Bool.true_or]

theorem product (k : Key) (s : Input) (w : Digits) (n : Nat) :
    ∃ m : Mask,∀ v : Digits, Same v w (2*n-1) →
      turn k s v (n+1) 1=applyGate m (turn k s v n 1) (v (2*n)) (v (2*n+1)) := by
  obtain ⟨m,g⟩ := Product.overlap 0 (Logic.packet s) (Logic.tape relayCode 39 k s w) (20+n)
  refine ⟨m,fun v h => ?_⟩
  have e := g (Logic.tape relayCode 39 k s v)
    (fun j l => tape_prefix k s h j (by omega))
  have u (i : Nat) : Logic.tape relayCode 39 k s v (40+i)=v i := by
    simp [Logic.tape,show ¬40+i=0 by omega,show ¬40+i≤39 by omega,show 40+i-39-1=i by omega]
  rw [show 2*(20+n)+1=40+(2*n+1) by omega,show 2*(20+n)=40+2*n by omega,u,u] at e
  unfold Product.sample at e
  rw [show Product.tick 0 (20+n)=tick n by
    unfold Product.tick tick;rw [show Wire.Stream.beginTime 0=9 from rfl];omega,
    show Product.tick 0 (20+n+1)=tick (n+1) by
    unfold Product.tick tick;rw [show Wire.Stream.beginTime 0=9 from rfl];omega] at e
  exact e

def combine (m : Mask) (u v c b a : Bool) :=
  a ^^ m.target ^^ (m.left && m.right) ^^ (u || v) ^^
    (c && !(m.right ^^ v)) ^^ (b && !(m.left ^^ u))

theorem cancels (m : Mask) (u v c b a : Bool) :
    (applyGate m c b a ^^ ((c ^^ u) || (b ^^ v)))=combine m u v c b a := by
  exact (show ∀ p q r u v c b a : Bool,
    (applyGate ⟨p,q,r⟩ c b a ^^ ((c ^^ u) || (b ^^ v)))=
      combine ⟨p,q,r⟩ u v c b a by decide) m.left m.right m.target u v c b a

theorem joint (k : Key) (s : Input) (w : Digits) (n : Nat) :
    ∃ m : Mask,∃ b : Bool,∀ v : Digits, Same v w (2*n-1) →
      let c := turn k s v n 1
      let y := turn k s v (n+1)
      let q := v (2*n)
      let r := v (2*n+1)
      let μ := left (turn k s w n)
      y 1=applyGate m c q r ∧ y 3=(c ^^ μ) ∧
        reuse y=((c ^^ μ) || (q ^^ b)) ∧
        run (install k s v) (tick (n+1)+1) 2=combine m μ b c q r := by
  obtain ⟨m,p⟩ := product k s w n
  obtain ⟨b,g⟩ := selected k s w n
  refine ⟨m,b,fun v l => ?_⟩
  have r := (runs k s v n).2.1
  rw [(fixed k s n l).1] at r
  refine ⟨p v l,r,g v l,?_⟩
  change (turn k s v (n+1) 1 ^^ Logic.awake (turn k s v (n+1)))=_
  rw [←reuse_test,p v l,g v l]
  exact cancels _ _ _ _ _ _

end Rule30.Grid.Feedback
