import Rule30.TrackFrontSignal

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

variable {x : Row} {a : Int} {k t : Nat}

structure Bar (f : Nat → Bool) (t : Nat) : Prop where
  high : f t=true
  three : f (t+3)=true
  four : f (t+4)=true
  five : f (t+5)=false
  seven : f (t+7)=false
  alarm : f (t+11)=false → f (t+6)=true ∧ f (t+8)=false ∧ f (t+9)=true ∧ f (t+10)=false
  quiet : f (t+11)=true → f (t+8)=f (t+9) ∧ (f (t+9)=true → f (t+10)=true)

theorem bar (h : Ready x a) (b : pin x a 0=true) : Bar (pin x a) 0 := by
  have q (i : Nat) (l : i≤11) :=
    hold h.1 (fun d=>Bool.false_ne_true ((h.2.1.mp d).symm.trans b)) l
  have r (i : Nat) (l : i≤11) (v : Bool)
      (e : ∀w : Fin 256,(mask i).testBit w.val=true → w.val.testBit 3=v) :
      pin x a i=v := by
    have c := e ⟨word (run x i) a 8,short ..⟩ (q i l).2
    dsimp only at c
    rw [Center.word_bit _ _ (by decide)] at c
    exact c
  have u := endTable ⟨word (run x 6) a 9,short ..⟩ (by
    dsimp only
    rw [show (256:Nat)=2^8 by decide,Port.shrink _ _ _ _ (by decide)]
    exact (q 6 (by decide)).2)
  have d (j : Nat) (l : j≤5) :
      tailBit (word (run x 6) a 9) j=pin x a (6+j) := by
    rw [tailBit,extend h b j l,Center.word_bit _ _ (by omega)]
    rfl
  dsimp only [End] at u
  rw [d 0 (by decide),d 1 (by decide),d 2 (by decide),d 3 (by decide),
    d 4 (by decide),d 5 (by decide)] at u
  exact ⟨b,r 3 (by decide) true (by decide +kernel),
    r 4 (by decide) true (by decide +kernel),r 5 (by decide) false (by decide +kernel),
    u.1,u.2.1,u.2.2⟩

def Open (x : Row) (a : Int) (k : Nat) := ∀j,j≤k → ¬Low x a j

theorem live (h : Ready x a) (b : Open x a k) : Bar (pin x a) (11*k) := by
  have e := Coupler.Wicket.before h (k:=k) (fun j l => b j (by omega))
  have g : pin (run x (11*k)) a 0=true := by
    cases f : run x (11*k) (a+3) with
    | true => exact f
    | false => exact False.elim (b k (by omega) f)
  have z := bar e g
  rcases z with ⟨p,q,r,s,u,v,w⟩
  unfold pin at *
  simp only [Nat.zero_add,←run_add,Nat.add_zero] at p q r s u v w
  exact ⟨p,q,r,s,u,v,w⟩

end Rule30.TrackFront.Signal
