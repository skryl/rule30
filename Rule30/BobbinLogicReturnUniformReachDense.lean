import Rule30.BobbinLogicReturnUniformReachStream

/-!
Dense raw output with the same population unit at every precision.
The initial count can also contain an unrestricted higher part above
a band of zero digits. Only the controller and leading pilot grow.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (rep)
open Branch (rank Same sec)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {p : Digit} {l w c : Tape} {k n : Nat}

theorem masked (a b n : Nat) :
    agree (setup p l w c (a+5^rank n*b)) (setup p l w c a) n := by
  intro j e
  have d := Nat.pow_dvd_pow 5 (show rank j ≤ rank n by unfold rank; omega)
  have t : (a+5^rank n*b)%5^rank j=a%5^rank j := by
    rw [←Nat.mod_mod_of_dvd (a+5^rank n*b) d,Nat.add_mul_mod_self_left,
      Nat.mod_mod_of_dvd a d]
  have h : Same j (l++rep w (a+5^rank n*b)++c) (l++rep w a++c) := by
    intro s len
    simp only [Action.append]
    rw [reduce w _ ((Action.length ..).trans len) (a+5^rank n*b),
      reduce w _ ((Action.length ..).trans len) a,t]
  have e := congrArg State.write (Block.follows p _ _ _ h)
  exact e

theorem Split.minimum (s : Split k n p l w c) : k ≤ rank n := by
  apply Nat.le_of_not_lt
  intro d
  have a : 0 < 5^rank n := Nat.pow_pos (by decide)
  have e : 5^(rank n+1) ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) d
  rw [Nat.pow_succ] at e
  have z := s (0+5^rank n*1) 0 (by omega) (by omega) (masked 0 1 n)
  omega

def Dense (k n : Nat) (p : Digit) (l w : Tape) :=
  k ≤ rank n ∧
  ∀ h : Nat, ∃ m, ∀ f : Nat → Nat → Bool, ∃ v, ∀ a, a<5^k → ∀ b j, j<h →
    let x := Energy.literal p (m++l++rep w (a+5^rank (n+h+2)*b)++v)
    (line source x (stamp x (n+j+5)))[2]? = some (f j a)

theorem dense (s : Distinguish k n p l w c) : Dense k n p l w := by
  refine ⟨s.split.minimum,?_⟩
  intro h
  obtain ⟨m,z,t⟩ := pilot (n+h+3)
  have d := (s.addPrefix (z.smaller (by omega))).split
  refine ⟨m,?_⟩
  intro f
  obtain ⟨u,_,o⟩ := stream d m f h
  refine ⟨c++u,?_⟩
  intro a e b j r
  let A := a+5^rank (n+h+2)*b
  let X := setup p (m++l) w (c++u) A
  have g : n+j+3 < n+h+3 := by omega
  obtain ⟨v,q⟩ := birthAt t g X (l++rep w A++(c++u)) (by simp [X,setup,List.append_assoc])
  change (bits X (n+j+3+2))[2]? = _
  rw [q]
  have z : Head (lead m X (n+j+3)) (f j a) := by
    rw [lead_eq m (masked (p:=p) (l:=m++l) (w:=w) (c:=c++u) a b (n+h+2)) _ (by omega)]
    exact o j r a e
  exact z v

/-- Each input high is at absolute residue four. A single finite
duration n for the initial separation serves any later output length
h and every table of h bits per input. Input a alone uses b=0. -/
theorem constant (k : Nat) (p : Digit) (l : Tape) : ∃ n, Dense k n p l [4] := by
  obtain ⟨n,c,h⟩ := safe (p:=p) (l:=l) (w:=[4]) (strong k) (by decide)
    ((show ∀ i : Digit,0<Energy.mass (sec [4] i) by decide) _)
  exact ⟨n,dense h⟩

theorem arbitrary (k : Nat) (p : Digit) (l : Tape) (a : 0<Energy.mass w)
    (z : Branch.jump w≠0) : ∃ n, Dense k n p l w := by
  obtain ⟨n,_,_,_,t⟩ := strong k p l w a z 0 0
  exact ⟨n,dense t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
