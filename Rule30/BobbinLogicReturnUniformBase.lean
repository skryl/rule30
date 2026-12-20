import Rule30.BobbinLogicBranchSharp

/-!
A full orbit of length 25 on the first two incoming phases can be
guaranteed just from the root shift and the mass modulo five.
Every orbit on triples therefore meets exactly one of the five
distinguished addresses [0,0,i].
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act below rep)
open Branch (jump weight Match rank)
set_option Elab.async false

def Good (u : Tape) := jump u ≠ 0 ∧ weight u ≠ 0

instance (u : Tape) : Decidable (Good u) := by
  unfold Good
  infer_instance

def Full (n : Nat) (u : Tape) :=
  ∀ s : Tape, s.length = n → ∀ m, act (rep u m) s = s ↔ 5 ^ rank n ∣ m

variable {w u : Tape}

theorem hit (a d : Digit) (h : d ≠ 0) : ∃ k : Digit, a + k*d = 0 :=
  ⟨(0-a)*d*d*d, by decide +revert⟩

theorem add (w : Tape) (k : Nat) :
    jump (rep w k) = phase k * jump w := by
  induction k with
  | zero => exact (show ∀ d : Digit, 0 = 0*d by decide) _
  | succ k ih =>
    rw [rep, Branch.joinJump, ih, phase.add]
    exact (show ∀ a b : Digit, a + b*a = (b+1)*a by decide) _ _

theorem digit (w : Tape) (a : Digit) (k : Nat) :
    act (rep w k) [a] = [a + phase k * jump w] := by
  rw [act, act, Affine.endAt]
  exact congrArg (fun z => [a+z]) (add w k)

theorem five (h : Good w) (a : Digit) :
    jump (below (rep w 5) [a]) = weight w := by
  change Affine.totalOf Affine.jump (send a (rep w 5)).ones = _
  rw [Affine.turnsFive, (Affine.sumFive a _ w).2, if_neg h.1]

theorem pair (h : Good w) (a b : Digit) (k : Nat) :
    act (rep w (5*k)) [a,b] = [a, b + phase k * weight w] := by
  have z := Affine.multiply (w := rep w 5) (s := [a]) (Action.rep.first w a []) k
  rw [rep.mul]
  change act _ ([a]++[b]) = _
  rw [Action.extend, z.1, z.2, digit, five h]
  rfl

theorem one (h : Good w) (a : Digit) (m : Nat)
    (q : act (rep w m) [a] = [a]) : 5 ∣ m := by
  rw [digit] at q
  exact Nat.dvd_of_mod_eq_zero (show (phase m).val = 0 from
    congrArg Fin.val ((show ∀ a k d : Digit, d ≠ 0 → a+k*d=a → k=0 by decide)
      a _ _ h.1 (List.cons.inj q).1))

theorem two (h : Good w) (a b : Digit) (m : Nat)
    (q : act (rep w m) [a,b] = [a,b]) : 25 ∣ m := by
  have z := q
  change act _ ([a]++[b]) = [a]++[b] at z
  rw [Action.extend] at z
  obtain ⟨k,rfl⟩ := one h a m (List.append_inj_left z (Action.length ..))
  rw [pair h] at q
  have e : phase k = 0 := (show ∀ a k d : Digit, d ≠ 0 → a+k*d=a → k=0 by decide)
    b _ _ h.2 (List.cons.inj (List.cons.inj q).2).1
  exact Nat.mul_dvd_mul_left 5 (Nat.dvd_of_mod_eq_zero (congrArg Fin.val e))

theorem short (h : Good w) (n : Nat) (l : n ≤ 2) : Full n w := by
  intro s len m
  refine ⟨?_, fun e => (Branch.sharp n m).mpr e w s len⟩
  match s with
  | [] => rw [←len]; exact fun _ => Nat.one_dvd _
  | [a] => rw [←len, show 5 ^ rank [a].length = 5 by simp only [List.length_cons,List.length_nil];decide]; exact one h a m
  | [a,b] => rw [←len, show 5 ^ rank [a,b].length = 25 by simp only [List.length_cons,List.length_nil];decide]; exact two h a b m
  | _::_::_::_ => simp at len; omega

def point (i : Digit) : Tape := [0,0,i]

theorem reach (h : Good w) (a b c : Digit) (s : Tape) :
    ∃ j i t, t.length = s.length ∧
      act (rep w j) (a::b::c::s) = point i ++ t := by
  obtain ⟨k, hk⟩ := hit a _ h.1
  let u := below (rep w k.val) [a]
  let y := (send b u).write
  obtain ⟨r, hr⟩ := hit y _ h.2
  let v := below u [b]
  let z := below (rep w (5*r.val)) [0,y]
  have e (x : Digit) : phase x.val = x := by decide +revert
  refine ⟨k.val+5*r.val, (send (send c v).write z).write,
    act (send (send c v).write z).ones (act (send c v).ones s), ?_, ?_⟩
  · rw [Action.length, Action.length]
  rw [rep.add, Action.append]
  change act _ (act _ ([a]++[b]++c::s)) = _
  rw [List.append_assoc, Action.extend, digit, e, hk]
  change act _ ([0]++act u ([b]++c::s)) = _
  rw [Action.extend u, act, act, ← List.append_assoc]
  change act _ ([0,y]++act v (c::s)) = _
  rw [Action.extend, pair h, e, hr]
  rfl

theorem commute (w s : Tape) (m k : Nat) (e : act (rep w m) s=s) :
    act (rep w m) (act (rep w k) s) = act (rep w k) s := by
  rw [← Action.append, ← rep.add, Nat.add_comm, rep.add, Action.append, e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
