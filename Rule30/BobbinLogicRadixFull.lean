import Rule30.BobbinLogicRadixRelay

/-! Uniform attainment of the extremal orbit size. At every finite
depth there is a single positive word for which every history has
the full period. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (Match rank)
set_option Elab.async false

def Full (n : Nat) (w : Tape) :=
  ∀s : Tape,s.length=n → ∀m,act (rep w m) s=s → 5^rank n∣m

variable {w : Tape} {v : Digit → Tape} {n : Nat}

theorem Full.two (h : Good w) : Full 2 w := by
  intro s l m a
  match s with
  | [i,j] =>
    rw [show rank 2=2 by decide]
    exact returns h _ _ _ a
  | [] | [_] | _::_::_::_ => simp at l

theorem Full.lift (h : Good w) (p : Relay n w v) (g : ∀j,Full n (v j)) :
    Full (n+3) w := by
  intro s l m a
  match s with
  | [] | [_] | [_,_] => simp at l
  | i::j::k::s =>
    have c : s.length=n := by simp at l;omega
    have e : act (rep w m) [i,j]=[i,j] := by
      change act (rep w m) ([i,j]++k::s)=[i,j]++k::s at a
      rw [Action.extend] at a
      exact List.append_inj_left a (Action.length ..)
    obtain ⟨u,rfl⟩ := returns h _ _ _ e
    obtain ⟨r,d,t,y,f⟩ := carry h i j k s
    have z := commute w (i::j::k::s) (25*u) r
    rw [a,y,p.iterate _ _ (f.trans c)] at z
    have b := g d t (f.trans c) u (List.append_cancel_left z)
    rw [show rank (n+3)=2+rank n by unfold rank;omega,Nat.pow_add]
    exact Nat.mul_dvd_mul_left 25 b

theorem factor (j : Digit) (k u : Nat) (a : 5^k∣copies j*u) : 5^k∣u := by
  induction k generalizing u with
  | zero => exact Nat.one_dvd _
  | succ k ih =>
    rw [Nat.pow_succ'] at a ⊢
    have p := Nat.dvd_trans (Nat.dvd_mul_right 5 (5^k)) a
    have z : copies j=1 ∨ copies j=3 ∨ copies j=4 :=
      (show ∀d : Digit,copies d=1 ∨ copies d=3 ∨ copies d=4 by decide) j
    have d : 5∣u := by rcases z with h|h|h <;> rw [h] at p <;> omega
    obtain ⟨m,rfl⟩ := d
    rw [Nat.mul_left_comm] at a
    exact Nat.mul_dvd_mul_left 5 (ih m (Nat.dvd_of_mul_dvd_mul_left (by decide) a))

theorem Full.power (h : Full n w) (j : Digit) : Full n (rep w (copies j)) := by
  intro s l m a
  rw [←Action.rep.mul] at a
  exact factor j _ _ (h s l _ a)

theorem build (k : Nat) (i : Mode) :
    ∃w,Match w (base i) ∧ Full (3*k+2) w := by
  induction k generalizing i with
  | zero =>
    have h := (Branch.matchValid 0).refl (base i)
    exact ⟨base i,h,Full.two (good h)⟩
  | succ k ih =>
    let g := fun j => Classical.choose (ih j)
    have a (j : Mode) : Match (g j) (base j) ∧ Full (3*k+2) (g j) :=
      Classical.choose_spec (ih j)
    let f (j : Digit) := rep (g (mode j)) (copies j)
    have b (j : Digit) : Full (3*k+2) (f j) := (a _).2.power _
    have c (j : Digit) : Match (below (rep (base i) 25) (port j)) (f j) := by
      have r := Branch.matchValid 0
      exact r.trans (base.profile i j) (r.sym (r.rep (a _).1 _))
    obtain ⟨u,m,p⟩ := relay (good ((Branch.matchValid 0).refl (base i))) c (3*k+2)
    rw [show 3*(k+1)+2=3*k+2+3 by omega]
    exact ⟨u,m,Full.lift (good m) p b⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
