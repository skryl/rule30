import Rule30.ForwardChainInputs
import Rule30.TwinRelayPeriod

/-!
An explicit fixed stock. Each default record inverts the selected bit.
The left background follows a recurrence of memory 91. Once two such
windows agree, the entire future agrees.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

def invert : Command := ⟨⟨⟨true,true⟩,⟨true,false⟩⟩,0⟩

def defaults : Program := fun _ => invert

def wallpaper := stream defaults

theorem invert_bit (s : Bool) : invert.data.eval s=(!s) := by cases s <;> rfl

theorem fixed_width (n : Nat) : base defaults n=6+89*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [base,ih,show (defaults n).width=89 by rfl,Nat.mul_succ,Nat.add_assoc]

theorem recurrence (j : Nat) : wallpaper (89+j)=Loop.back .cold wallpaper j :=
  rest defaults _

private def packed (x : Tape) (j n : Nat) :=
  (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).toNat

private theorem bounded (x : Tape) (j n : Nat) : packed x j n<2^n := by
  unfold packed
  simpa using (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).isLt

private theorem unpacked (x : Tape) (j n k : Nat) (u : k<n) :
    (packed x j n).testBit k=x (j+k) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun k : Fin n => x (j+k.val)))).getLsbD k=_
  rw [BitVec.getLsb_ofBoolListLE]
  simp [List.getD,u]

theorem repeating : ∃ b r,0<r ∧ b+r≤2^91 ∧ Repeats wallpaper b r := by
  obtain ⟨b,t,l,u,e⟩ := Cascade.duplicate (2^91)
    (fun j => packed wallpaper j 91) (fun _ => bounded _ _ _)
  refine ⟨b,t-b,by omega,by omega,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases q : i<b+91
    · have v := congrArg (fun n : Nat => n.testBit (i-b)) e
      dsimp only at v
      rw [unpacked _ _ _ _ (by omega),unpacked _ _ _ _ (by omega),
        show b+(i-b)=i by omega,show t+(i-b)=i+(t-b) by omega] at v
      exact v.symm
    rw [show i+(t-b)=89+(i-89+(t-b)) by omega,recurrence,
      show i=89+(i-89) by omega,recurrence,Nat.add_sub_cancel_left]
    apply Loop.back_shift _ (by omega)
    exact fun j _ _ => ih j (by omega) (by omega)

theorem same_tail (p q : Program) (n : Nat) (a : shift p n=shift q n)
    (j : Nat) (b : 2*n≤j) :
    stream p (base p n-6+j)=stream q (base q n-6+j) := by
  induction n generalizing p q j with
  | zero => rw [at_zero,at_zero] at a;rw [a]
  | succ n ih =>
    have u := increasing (tail p) n
    have v := increasing (tail q) n
    have t (r : Program) : shift (tail r) n=shift r (n+1) := by
      funext k
      rw [shift,tail,shift,show n+k+1=n+1+k by omega]
    have h : shift (tail p) n=shift (tail q) n := by rw [t,t,a]
    rw [head_span,head_span,
      show (p 0).width+base (tail p) n-6+j=(p 0).width+(base (tail p) n-6+j) by omega,
      show (q 0).width+base (tail q) n-6+j=(q 0).width+(base (tail q) n-6+j) by omega,rest,rest]
    have rel (r : Program) : Loop.back .cold (stream (tail r)) (base (tail r) n-6+j)=
        Loop.back .cold (Loop.drop (stream (tail r)) (base (tail r) n-6)) j := by
      obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
      rw [show j=l+2 by omega,← Nat.add_assoc,Loop.back,Loop.back,Loop.drop,Loop.drop,
        Loop.drop,Nat.add_assoc,Nat.add_assoc]
    rw [rel,rel]
    exact Loop.back_local _ (fun k _ _ => ih _ _ h k (by omega))

theorem aligned (p : Program) (s : Bool) (n : Nat) (a : shift p n=defaults)
    (j : Nat) (b : 2*n≤j) : seed p s (base p n+j)=wallpaper (89*n+j) := by
  have h := increasing p n
  have t := same_tail p defaults n a j b
  rw [fixed_width,show 6+89*n-6=89*n by omega] at t
  rw [seed,put,if_neg (by omega),show base p n+j-6=base p n-6+j by omega]
  exact t

end Rule30.Twin.Dual.Chain
