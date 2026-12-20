import Rule30.BobbinLogicReturnUniformPatch
import Rule30.BobbinLogicReturnUniformSeed

/-!
A round of 25 visits exactly one corrected address. On returning
there the suffix undergoes the desired smaller action, simultaneously
on all five orbits. Transport from the distinguished addresses to
all triples uses only a power of the same word.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act below rep)
open Branch (Match Node Same rank matchValid)
set_option Elab.async false

variable {n : Nat} {c v : Digit → Tape} {b u w : Tape}

theorem skip (h : Good b) (p : Patch n c u) (m : Nat) (l : 0 < m) (r : m < 25)
    (i : Digit) (s : Tape) (size : s.length = n) :
    act u (act (rep b m) (point i++s)) = act (rep b m) (point i++s) := by
  let t := act (rep b m) [0,0]
  have z : t.length = 2 := Action.length ..
  have ne : t ≠ [0,0] := fun eq => Nat.not_le_of_lt r (Nat.le_of_dvd l (two h _ _ m eq))
  change act u (act _ ([0,0]++(i::s))) = act _ ([0,0]++(i::s))
  rw [Action.extend]
  obtain ⟨a,d,e⟩ : ∃ a d, t=[a,d] := by
    match t with
    | [a,d] => exact ⟨a,d,rfl⟩
    | [] | [_] | _::_::_::_ => simp at z
  have off : a≠0 ∨ d≠0 := by
    by_cases x : a=0
    · exact Or.inr (fun y => ne (by rw [e,x,y]))
    exact Or.inl x
  rw [show act (rep b m) [0,0] = [a,d] from e, act]
  exact p.off _ _ _ _ off ((Action.length ..).trans size)

theorem alone (h : Good b) (p : Patch n c u) (m : Nat) (r : m < 25)
    (i : Digit) (s : Tape) (size : s.length = n) :
    act (rep (u++b) (m+1)) (point i++s) =
    act (rep b (m+1)) (point i++act (c i) s) := by
  induction m with
  | zero =>
    have one (x : Tape) : rep x 1 = x := by simp [rep]
    rw [one, one, Action.append, p.on i s size]
  | succ m ih =>
    rw [rep.back, rep.back b (m+1), Action.append, Action.append (rep b (m+1)),
      ih (by omega), Action.append u b,
      skip h p (m+1) (by omega) r i _ ((Action.length ..).trans size)]

def Relay (n : Nat) (w : Tape) (v : Digit → Tape) :=
  ∀ i s, s.length=n →
    act (rep w 25) (point i++s) = point i++act (v i) s

theorem relay (h : Good b) (p : Patch n c u)
    (f : ∀ i, Same n (c i++child b i) (v i)) : Relay n (u++b) v := by
  intro i s size
  have a := alone h p 24 (by decide) i s size
  rw [Action.extend (rep b (24+1)), show act (rep b (24+1)) (point i) = point i from Affine.three b 0 0 i,
    ← Action.append, show below (rep b (24+1)) (point i) = child b i from rfl, f i s size] at a
  exact a

theorem Relay.repeat (r : Relay n w v) (m : Nat) (i : Digit) (s : Tape)
    (size : s.length = n) :
    act (rep w (25*m)) (point i++s) = point i++act (rep (v i) m) s := by
  rw [rep.mul]
  induction m with
  | zero => rw [rep, rep, Action.none, Action.none]
  | succ m ih =>
    rw [rep.back, rep.back (v i), Action.append, ih, r i _ ((Action.length ..).trans size),
      Action.append]

theorem Relay.full (r : Relay n w v) (h : Good w) (f : ∀ i, Full n (v i)) :
    Full (n+3) w := by
  intro s len m
  refine ⟨?_, fun e => (Branch.sharp _ _).mpr e w s len⟩
  intro fixed
  match s with
  | [] | [_] | [_,_] => simp at len
  | a::b::d::s =>
    simp only [List.length_cons] at len
    obtain ⟨j,i,t,l,e⟩ := reach h a b d s
    have g := commute w _ m j fixed
    rw [e] at g
    have q := g
    change act _ ([0,0]++i::t) = [0,0]++i::t at q
    rw [Action.extend] at q
    obtain ⟨k,rfl⟩ := two h 0 0 m (List.append_inj_left q (Action.length ..))
    rw [r.repeat k i t (by omega)] at g
    have d := (f i t (by omega) k).mp (List.append_cancel_left g)
    rw [show rank (n+3) = 2+rank n by unfold rank; omega, Nat.pow_add]
    exact Nat.mul_dvd_mul_left 25 d

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
