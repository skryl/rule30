import Rule30.LampRailTable

/-!
For each accepted clock phase and any eastern suffix, independently
choose both input bits and the value left on their meeting site.
-/
namespace Rule30.Quick.LampRail
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem written (x k : Nat) (b : Bool) (i : Nat) :
    (put x k b).testBit i=if i=k then b else x.testBit i := by
  by_cases l : i=k
  · subst i
    cases b <;> simp [put,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  cases b <;> simp [put,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,l,Ne.symm l]

variable {x y t m : Nat}

theorem samePut (h : Agree x y m) (k : Nat) (b : Bool) :
    Agree (put x k b) (put y k b) m := by
  intro i l
  rw [written,written,h i l]

theorem samePermit (h : Agree x y 12) (t : Nat) (b : Bool) :
    permit x t b=permit y t b := by
  rw [permit,permit,h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]

theorem same (h : Agree x y 12) (l : phase t) (a b c : Bool) :
    test x t a b c=test y t a b c := by
  have p : Agree (send x a b) (send y a b) 12 := samePut (samePut h _ _) _ _
  have q : Agree (got x a b c) (got y a b c) 10 := samePut (Agree.sweep p) _ _
  have r : Agree (pre x t a b c) (pre y t a b c) 6 :=
    Agree.sweep (q.smaller (by unfold phase at l;omega))
  have k : Agree (post x t a b c) (post y t a b c) 5 := r.tick false
  unfold test LampLag.high
  rw [r 0 (by decide),k 0 (by decide),k 1 (by decide),k.mark (by decide),samePermit h]

theorem outputTable (h : blank x=true) (l : phase t) (a b c : Bool) :
    test x t a b c=true := by
  have f : Agree x (x%32) 5 := Agree.truncate x 5
  have z : blank (x%32)=true := by
    rw [blank,←f 1 (by decide),←f 2 (by decide),←f 3 (by decide)];exact h
  have q := (show ∀ i : Fin 32, blank i.val=true →
    i.val%2+16*(i.val/16)=i.val by decide) ⟨x%32,by omega⟩ z
  change x%32%2+16*(x%32/16)=x%32 at q
  let i := x%32%2+2*(x%32/16)
  have l' : t=1 ∨ t=3 ∨ t=5 := l
  have p := table ⟨i,by unfold i;omega⟩ ⟨x/32%128,by omega⟩ ⟨t/2,by omega⟩ a b c
  dsimp only at p
  rw [show i%2+16*(i/2)+32*(x/32%128)=x%4096 by unfold i;omega,
      show 1+2*(t/2)=t by omega] at p
  rw [same (Agree.truncate x 12) l]
  exact p

end Rule30.Quick.LampRail
