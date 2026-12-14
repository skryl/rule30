import Rule30.DiamondRewrite

/-!
After arbitrary assignments at both write times, the whole next
register and the remaining command stream still satisfy the same
invariant. No assignment in the ordinary experiment is required.
-/
namespace Rule30.Diamond
open Packet Plan.Packed Stride Cert
open Forward (put)

variable {r : Row} {j : Int} {c : Bool} {p : Program}

theorem protected_left (r : Row) (j : Int) (u v z : Bool)
    (i : Int) (lt : i < j-584) :
    run (send r j u v z) 178 i=run r 288 i := by
  rw [show (288:Nat)=48+62+178 by decide,run_add,run_add]
  apply light_cone
  intro k _ hk
  rw [send,put,if_neg (by omega)]
  apply light_cone
  intro l _ hl
  rw [assign,put,if_neg (by omega),put,if_neg (by omega)]

theorem resume (h : Ready r j c p) (u v z : Bool) :
    Ready (run (send r j u v z) 178) (j-148)
      (route c u z) (fun i => p (i+1)) := by
  have a := Has.split (n:=436) (m:=76) (a:=packet (p 1))
    (b:=state (route c u z)) (register h u v z)
  rw [show j-584+↑(436:Nat)=j-148 by omega] at a
  refine ⟨a.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-148) 0=j-584 by
      change j-148-436*((0:Int)+1)=j-584;omega]
    exact a.1
  | succ k =>
    intro i hi
    rw [(next h).tape (k+1) i hi]
    apply (protected_left _ _ _ _ _ _ _).symm
    change i<436 at hi
    change j-148-436*(↑(k+1:Nat)+1)+↑i<j-584
    omega

theorem after_pair (h : Ready r j c p) (u v : Bool) :
    Ready (run (assign r j u v) 240) (j-148)
      (route c u (!(rewrite c u v))) (fun i => p (i+1)) := by
  have a := resume h u v (!(rewrite c u v))
  rwa [corrected h,← run_add] at a

theorem after_last (h : Ready r j c p) (z : Bool) :
    Ready (run (put (run r 110) (j+21) z) 178) (j-148)
      (route c (p 0).1 z) (fun i => p (i+1)) := by
  have a := resume h (p 0).1 (updated c (p 0).2) z
  rwa [send,same h,← run_add] at a

theorem substitution (h : Ready r j c p) (u v z : Bool) :
    let q := assign r j u v
    let t := send r j u v z
    q (j-41)=u ∧ q (j+47)=v ∧
    run q 61 (j+20)=rewrite c u v ∧ run q 62 (j+21)=(!(rewrite c u v)) ∧
    t (j+21)=z ∧ run t 178 (j-75)=route c u z ∧
    Ready (run t 178) (j-148) (route c u z) (fun i => p (i+1)) := by
  have a := resume h u v z
  have b := read a
  rw [show j-148+73=j-75 by omega] at b
  exact ⟨by simp [assign,put,show j-41≠j+47 by omega],by simp [assign,put],
    (toffoli h u v).1,(toffoli h u v).2,by simp [send,put],b,a⟩

theorem active (h : Ready r j true p) (v z : Bool) :
    run (assign r j false v) 61 (j+20)=(!v) ∧
    run (assign r j false v) 62 (j+21)=v ∧
    Ready (run (send r j false v z) 178) (j-148) z (fun i => p (i+1)) := by
  have a := toffoli h false v
  simp [rewrite] at a
  exact ⟨a.1,a.2,by simpa [route] using resume h false v z⟩

end Rule30.Diamond
