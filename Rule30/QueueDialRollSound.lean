import Rule30.QueueDialRoll

/-! Exact reconstruction of a finite moving ray from a column
certificate. The unbounded time quantifier includes every wrap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Roll
open Ruler (frame)
open Plan.Packed (ones ones_bit)
open Transit.Film (roll roll_bit)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

theorem positive (s : Pair) : 0<s.P := Nat.two_pow_pos _

private theorem block (p w t : Nat) (l : t<p) :
    (w &&& ones p).testBit t=w.testBit t := by
  rw [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true]

theorem copyBit (p w t : Nat) (b : Bool) (l : 0<p) :
    (copy p w b).testBit (t%(p*2^b.toNat))=w.testBit (t%p) := by
  cases b with
  | false =>
    rw [copy,if_neg (by decide),show p*2^Bool.false.toNat=p by simp]
    exact block _ _ _ (Nat.mod_lt _ l)
  | true =>
    rw [copy,if_pos rfl,show p*2^Bool.true.toNat=p*2 by simp,Nat.testBit_or,Nat.testBit_shiftLeft]
    have u := Nat.mod_lt t (by omega : 0<p*2)
    have h : t%(p*2)%p=t%p := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..)
    by_cases k : t%(p*2)<p
    · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,block _ _ _ k,
        ←h,Nat.mod_eq_of_lt k]
    rw [Nat.testBit_and,ones_bit,decide_eq_false k,Bool.and_false,Bool.false_or,
      decide_eq_true (by omega),Bool.true_and,block _ _ _ (by omega),←h,
      Nat.mod_eq_sub_mod (by omega : p≤t%(p*2)),Nat.mod_eq_of_lt (by omega : t%(p*2)-p<p)]

def Good (s : Pair) (x : Row) (a : Int) :=
  ∀t, frame x t a=s.x.testBit (t%s.P) ∧ frame x t (a+1)=s.y.testBit (t%s.P)

theorem verifiedStep {s f : Pair} {x : Row} {a : Int} {b : Bool}
    (h : Good s x (a+1)) (g : verified s f b=true) (e : x a=b) : Good f x a := by
  let d := !(f.n==s.n)
  have p : f.n=s.n+d.toNat ∧ f.y=copy s.P s.x d ∧ f.x.testBit 0=b ∧
      roll f.P 1 f.x=f.x ^^^ (f.y ||| copy s.P s.y d) := by
    simp only [verified,Bool.and_eq_true,beq_iff_eq] at g
    exact ⟨g.1.1.1,g.1.1.2,g.1.2,g.2⟩
  have q : f.P=s.P*2^d.toNat := by unfold Pair.P;rw [p.1,Nat.pow_add]
  have y (t : Nat) : frame x t (a+1)=f.y.testBit (t%f.P) := by
    rw [(h t).1,p.2.1,q,copyBit _ _ _ _ (positive s)]
  have z (t : Nat) : frame x t (a+2)=(copy s.P s.y d).testBit (t%f.P) := by
    rw [show a+2=a+1+1 by omega,(h t).2,q,copyBit _ _ _ _ (positive s)]
  intro t
  refine ⟨?_,y t⟩
  induction t with
  | zero => rw [Ruler.origin,Nat.zero_mod,p.2.2.1,e]
  | succ t ih =>
    rw [HeadPilot.tick,ih,y,z]
    have u := congrArg (fun w : Nat => w.testBit (t%f.P)) p.2.2.2
    dsimp only at u
    rw [roll_bit (positive f) _ _ (Nat.mod_lt _ (positive f)),Nat.add_mod_mod,
      Nat.add_comm 1,Nat.testBit_xor,Nat.testBit_or] at u
    exact u.symm

private theorem high {z w : Nat} (h : z<2^w) (t i : Nat) (l : w≤i) :
    (Ray.walk z t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) l))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i l,ih _ (by omega),ih _ (by omega)]
    rfl

theorem read {z w : Nat} {x : Row} {a : Int}
    (g : Fast.Top x a z) (h : z<2^w) (p : check z w w=true) (t i : Nat) (l : i<w) :
    frame x t (a+↑i)=atTime z w t i := by
  have prefixCheck (j : Nat) (b : j≤w) : check z w j=true := by
    have u (k : Nat) (d : j≤k) (e : check z w k=true) : check z w j=true := by
      induction k with
      | zero => rwa [show j=0 by omega]
      | succ k ih =>
        by_cases v : j=k+1
        · rw [v,e]
        rw [check,Bool.and_eq_true] at e
        exact ih (by omega) e.2
    exact u w b p
  have a₁ (j : Nat) (b : j≤w) : Good (build z w j) x (a+↑(w-j:Nat)) := by
    induction j with
    | zero =>
      intro s
      rw [Nat.sub_zero,g.run,show a+↑w+1=a+↑(w+1:Nat) by omega,g.run,
        high h s w (by omega),high h s (w+1) (by omega),build,Nat.zero_testBit]
      exact ⟨rfl,rfl⟩
    | succ j ih =>
      have u := prefixCheck _ b
      rw [check,Bool.and_eq_true] at u
      apply verifiedStep _ u.1
      · rw [g,show w-(j+1)=w-1-j by omega]
      rw [show a+↑(w-(j+1):Nat)+1=a+↑(w-j:Nat) by omega]
      exact ih (by omega)
  have q := (a₁ (w-i) (by omega) t).1
  rw [show w-(w-i)=i by omega] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Roll
