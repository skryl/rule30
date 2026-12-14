import Rule30.MotorLoopCode

/-! Complete classification of the two-pass return for every finite payload.
Only bytes 05 and 35 (hexadecimal) bring back the full frame. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop
open Packet Plan.Packed

private def outcomes (r : Bool) : List (Nat × Nat) :=
  if r then [(62,frame 224)] else [(56,frame 2),(58,frame 8),(61,frame 32)]

private def back (p : Nat × Nat) :=
  Cone.variableTest (p.1+10) (join 1 10 681 p.2) 11 62 (outcomes (reuse (symbol p.2)))

set_option maxRecDepth 15000 in
private theorem second {p : Nat × Nat} (h : p∈cases11) :
    62≤p.1 ∧ p.1≤67 ∧ back p=true := by
  simp only [cases11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem decodes {w : Nat} {r : Bool}
    (e : ∃ p∈outcomes r, w%2^(min p.1 62)=p.2%2^(min p.1 62)) :
    w%2^62=frame 224 ↔ r=true := by
  obtain ⟨p,hp,eq⟩ := e
  cases r
  · simp [outcomes] at hp
    rcases hp with rfl|rfl|rfl <;> simp [frame,fixed,Nat.min_def] at eq ⊢ <;> omega
  simp [outcomes] at hp
  subst p
  simp [frame,fixed,Nat.min_def] at eq ⊢
  exact eq

theorem result (x : Nat) :
    advance (middle x)%2^62=frame 224 ↔ enabled x=true := by
  obtain ⟨p,hp,e⟩ := intermediate x
  obtain ⟨low,high,ok⟩ := second hp
  rw [Nat.min_eq_left high] at e
  have same : middle x%2^62=p.2%2^62 := bits_mod fun _ lt => mod_bits e (by omega)
  have sym : symbol (middle x)=symbol p.2 := by
    unfold symbol
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
    exact congrArg (· /2^54) same
  rw [enabled,sym,advance]
  apply decodes
  exact @possibilities (join 1 10 681 (middle x)) (p.1+10) 62 (join 1 10 681 p.2)
    (outcomes (reuse (symbol p.2))) (joined e) ok

theorem reload (x : Nat) :
    advance (middle x)=load (payload x) ↔ enabled x=true := by
  rw [←result,load,payload]
  unfold frame fixed
  omega

theorem no_frame {x : Nat} (e : enabled x=false) (y : Nat) :
    advance (middle x)≠load y := by
  intro eq
  have ret : enabled x=true := (result x).mp (by rw [eq,load]; unfold frame fixed;omega)
  rw [e] at ret
  contradiction

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
