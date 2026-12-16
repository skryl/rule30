import Rule30.PentaMirrorDriftSend

/-! The initial carrier is periodic. One physical bit changes for
each admitted high. Every recorded bit is recoverable from one raw
cell at every later tick on its own eastbound characteristic. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

open HiddenTile

theorem repeatStock (i : Int) : stock (i+2364258)=stock i := by
  have r : ∀u : Int, rank (u-2364258)=rank u-34 := by
    intro u
    unfold rank
    (repeat' split) <;> omega
  have a (k : Int) : head (k-34)=head k-2364258 ∧ pier (k-34)=pier k ∧
      len (k-34)=len k ∧ offset (k-34)=offset k := by
    unfold head pier len offset stamp
    omega
  simp only [stock,surface,field,show ↑(0:Nat)-(i+2364258)=↑(0:Nat)-i-2364258 by omega,r,
    (a _).1,(a _).2.2.2,show ∀u v : Int,u-2364258-(v-2364258)=u-v by intros;omega]
  simp only [segment,(a _).2.1,(a _).2.2.1]

theorem lowPin (x : Row) (i : Int) (h : gate x i=true) : x i=false := by
  have w := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
  have b := Center.Reverse.head x i 26
  rw [w] at b
  rw [show wake%2=0 by decide] at b
  cases u : x i
  · rfl
  rw [u] at b
  exact False.elim ((by decide : (0:Nat)≠Bool.toNat true) b)

theorem change (b : Bits) (t : Nat) (i : Int) :
    inject (travel b t) (b t) i≠travel b t i ↔ b t=true ∧
      ∃k : Nat,t=send k ∧ i= -(↑(k%2):Int) := by
  rw [←punctual,inject]
  cases a : gate (travel b t) i
  · simp
  simp [lowPin _ _ a]

theorem bare (b : Bits) (t : Nat) (i : Int) (e : i< -2 ∨ 1<i) :
    travel b (t+1) i=step (travel b t) i := by
  have a (j : Int) (h : j< -1 ∨ 0<j) : inject (travel b t) (b t) j=travel b t j := by
    simp [inject,gate,show ¬(j=0 ∨ j= -1) by omega]
  rw [travel,step,step,a _ (by omega),a i (by omega),a _ (by omega)]

theorem transfer (b : Bits) (k : Nat) (t : Nat) (i : Int) (l : send k<t)
    (r : (t:Int)-i=early k) :
    travel b t i=(clock (b (send k)) (t+offset k)).testBit 25 := by
  have h := corresponding k
  have p : 0<len k := by unfold len;omega
  have a : log b t k=b (send k) := by rw [log,h.1,if_pos (by omega),Int.toNat_ofNat]
  rw [current,surface,field]
  simp only [r,←h.2.1,rankOf (head k) k (by omega) (by omega),a,Int.sub_self,
    segment,if_pos (show (0:Int)<26 by decide),Piece.bit,chunk]
  rfl

theorem invert (b : Bool) (t : Nat) :
    ((clock b t).testBit 25 ^^ (clock false t).testBit 25)=b := by
  have e : ∀ u : Bool, ∀ p : Fin 17,
      ((clock u p.val).testBit 25 ^^ (clock false p.val).testBit 25)=u := by
    decide +kernel
  simpa only [clock_mod] using e b ⟨t%17,by omega⟩

theorem dependence (b c : Bits) (k t : Nat) (l : send k<t) :
    travel b t (↑t-early k)≠travel c t (↑t-early k) ↔ b (send k)≠c (send k) := by
  rw [transfer _ k _ _ l (by omega),transfer _ k _ _ l (by omega)]
  constructor
  · intro a h;rw [h] at a;contradiction
  intro a h
  apply a
  rw [←invert (b (send k)) (t+offset k),←invert (c (send k)) (t+offset k),h]

end Rule30.Penta.Mirror.Drift
