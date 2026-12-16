import Rule30.TrackFrontSignalLimit

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

/-! Diagnostic on a separate copy. Forcing the last bit of 10010
high before the low visit restores a ready, high 0101 gate. -/

open Coupler.Wicket (veto ready)
open Center (word_bit)

variable {x : Row} {a : Int} {k : Nat}

theorem ahead (d : Band x a 392 8 (mask 10)) (z : step x (a+3)=false) :
    word x a 5=2 := by
  have t : ∀w : Fin 256,(mask 10).testBit w.val=true →
      (Center.driven (w.val%32) true%16).testBit 3=false → w.val%32=2 :=
    by decide +kernel
  have v := Center.Masks.word_next x (a-1) 4
  rw [Int.sub_add_cancel,d.1 _ (by omega),show 392+(a-1-a)=391 by omega,
    show bit 391=true by decide] at v
  have y := t ⟨word x a 8,short ..⟩ d.2
  dsimp only at y
  rw [show (32:Nat)=2^5 by decide,Port.shrink _ _ _ _ (by decide),
    show (16:Nat)=2^4 by decide,←v,word_bit _ _ (by decide)] at y
  exact y z

theorem patch (d : Base x a 392) (z : word x a 5=2) :
    x (a+3)=false ∧ Ready (step (veto x a)) a ∧
      word (step (veto x a)) a 4=10 := by
  have r (j : Nat) (l : j<5) : x (a+↑j)=(2:Nat).testBit j := by
    rw [←z,word_bit _ _ l]
  have b : Base (veto x a) a 392 := by
    intro i l
    rw [veto,if_neg (by omega),d i l]
  have g : Base (step (veto x a)) a 2 := by
    have n := b.next (d:=false) (by right;left;decide)
    rw [show back false=0 by rfl,Int.sub_zero] at n
    exact n.phase (by decide)
  have c : word (veto x a) a 5=10 := by
    have r₀ : x a=false := by simpa using r 0 (by decide)
    have r₁ : x (a+1)=true := by simpa using r 1 (by decide)
    have r₂ : x (a+2)=false := by simpa using r 2 (by decide)
    have r₄ : x (a+4)=false := by simpa using r 4 (by decide)
    simp only [word,veto,show a+1+1=a+2 by omega,show a+2+1=a+3 by omega,
      show a+3+1=a+4 by omega,if_neg (by omega : a≠a+3),if_neg (by omega : a+1≠a+3),
      if_neg (by omega : a+2≠a+3),if_neg (by omega : a+4≠a+3),if_pos rfl,r₀,r₁,r₂,r₄]
    rfl
  have t : word (step (veto x a)) a 4=10 := by
    have y := Center.Masks.word_next (veto x a) (a-1) 4
    rw [Int.sub_add_cancel,c,b _ (by omega),show 392+(a-1-a)=391 by omega] at y
    rw [y];decide
  exact ⟨r 3 (by decide),ready g t,t⟩

theorem inhibit (h : Ready x a) (f : FirstLow x a (k+1)) :
    let y := run x (11*k+10)
    y (a+3)=false ∧ Ready (step (veto y a)) a ∧
      word (step (veto y a)) a 4=10 := by
  have r := Coupler.Wicket.before h (k:=k) (fun j l => f.2 j (by omega))
  have n : ¬Coupler.Wicket.fire (run x (11*k)) a :=
    fun e => f.2 k (by omega) (r.2.1.mp e)
  have v := hold r.1 n (t:=10) (by decide)
  rw [←run_add] at v
  have z := f.1
  rw [Low,Nat.mul_succ] at z
  exact patch v.1 (ahead v z)

end Rule30.TrackFront.Signal
