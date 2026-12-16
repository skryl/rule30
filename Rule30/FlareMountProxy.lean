import Rule30.FlareMountSimulation

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
open CTS (Program Config next halted initial)
set_option Elab.async false
open Fast (Clock raw shape)
open Focus.Path (live state)
open Ruler (frame)

/-- For the alarm only, every unaligned rule becomes one full
cycle of highs. The actual moving program remains untouched. -/
def proxy (p : Program) : Program where
  size := p.size
  positive := p.positive
  rules i := if (p.rules i).length%p.size=0 then p.rules i
    else List.replicate p.size true

variable {p : Program} {e a n k : Nat} {w : Word} {i : Phase p}

theorem alignedProxy (p : Program) : Aligned (proxy p) := by
  intro i
  dsimp [proxy]
  split
  · assumption
  rw [List.length_replicate,Nat.mod_self]

theorem allSeen (p : Program) (a : Nat) (f : Mask p)
    (l : k<n) (z : f (phase p (a+k))=true) :
    sees p a f (List.replicate n true)=true := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,sees]
    cases k with
    | zero => rw [Nat.add_zero] at z;simp [z]
    | succ k =>
      rw [ih (a+1) (k:=k) (by omega) (by rw [show a+1+k=a+(k+1) by omega];exact z)]
      simp

theorem wrap (p : Program) (e : Nat) (i : Phase p) :
    ∃ k<p.size, phase p (e+k)=i := by
  let r := e%p.size
  have x : r<p.size := Nat.mod_lt _ p.positive
  by_cases u : r≤i.val
  · refine ⟨i.val-r,by omega,Fin.ext ?_⟩
    change (e+(i.val-r))%p.size=_
    rw [←Nat.mod_add_mod,show e%p.size+(i.val-r)=i.val by change r+(i.val-r)=_;omega,
      Nat.mod_eq_of_lt i.isLt]
  refine ⟨p.size+i.val-r,by omega,Fin.ext ?_⟩
  change (e+(p.size+i.val-r))%p.size=_
  rw [←Nat.mod_add_mod,show e%p.size+(p.size+i.val-r)=p.size+i.val by
      change r+(p.size+i.val-r)=_;omega,Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]

theorem reserved (e : Nat) (u : (p.rules i).length%p.size≠0) (n : Nat) :
    layer (proxy p) e n i=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer,roll,show (proxy p).rules i=List.replicate p.size true from if_neg u]
    obtain ⟨d,l,g⟩ := wrap (proxy p) e i
    exact allSeen _ _ _ l (by rw [g];exact ih)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest.Mount
