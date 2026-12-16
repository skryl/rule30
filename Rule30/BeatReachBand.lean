import Rule30.BeatReach

namespace Rule30.Coupler.Beat.Reach
open Center.Reverse (word short)
open Center.Masks (repeatBlock repeat_bit full full_bit pre pre_step)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 262144
set_option Elab.async false

variable {z : Row} {a : Int} {j t k n : Nat}

theorem high (g : Through z a k) (l : j<k) : run z (8*j) (a+3)=true := by
  cases e : run z (8*j) (a+3) with
  | true => rfl
  | false => exact False.elim (g j l e)

theorem leftOnce (h : Ready z a) (e : z (a+3)=true) (l : t<8)
    (i : Int) (u : i≤a+1) : run z t i=clock a t i := by
  have f := reached h e (show t≤8 by omega)
  by_cases r : i<a-1
  · exact f.1 i r
  have table : ∀s : Fin 8,∀w : Fin 64,(states true s.val).testBit w.val=true →
      ∀j : Fin 3,w.val.testBit j.val=bit (↑j.val-1+10*↑s.val) := by decide +kernel
  let b : Fin 3 := ⟨(i-(a-1)).toNat,by omega⟩
  have p : (b.val:Int)=i-(a-1) := by unfold b;simp;omega
  have q := table ⟨t,l⟩ ⟨word (run z t) (a-1) 6,short ..⟩ f.2 b
  dsimp only at q
  rw [Center.word_bit _ _ (by omega),show a-1+↑b.val=i by omega,
    show (b.val:Int)-1=i-a by omega] at q
  exact q

theorem left (h : Ready z a) (g : Through z a k) (l : t<8*k)
    (i : Int) (u : i≤a+1) : run z t i=clock a t i := by
  have q := leftOnce (ready h (k:=t/8) (fun j d=>g j (by omega)))
    (high g (by omega)) (show t%8<8 by omega) i u
  rw [←run_add,show 8*(t/8)+t%8=t by omega] at q
  rw [q,clock,clock]
  exact same (by omega)

theorem walk {m : Nat} (h : Ready z a) (g : Through z a 9) (l : t+m≤64)
    (p : (avoid t m).testBit (word (run z t) (a+2) 16)=true) :
    ∃s : Nat,s≤64 ∧ (bad s).testBit (word (run z s) (a+2) 16)=true := by
  induction m generalizing t with
  | zero => exact ⟨t,l,p⟩
  | succ m ih =>
    rw [avoid,Nat.testBit_or,Bool.or_eq_true] at p
    rcases p with q|q
    · exact ⟨t,by omega,q⟩
    apply ih (t:=t+1) (by omega)
    rw [run,show a+2=a+1+1 by omega]
    apply pre_step
    rw [left h g (by omega) _ (by omega),clock,show a+1-a=1 by omega,
      show a+1+1=a+2 by omega]
    exact q

end Rule30.Coupler.Beat.Reach
