import Rule30.ForwardLoomPostingTrace

/-! Erasing a selected high data slot prevents any parse with
a high in that slot. This includes all proposed addresses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
open Pulse (Word)
open Flare.Key (digits)

variable {c : Clock} {x : Row} {w v : Word} {n i j k : Nat}

private theorem sameLow (p : c.parse x i v=true) (l : k≤precision i v)
    (e : ∀ r>c.tap k,x r=c.row n r) :
    (c.E+n)%2^k=launch i v%2^k := by
  let z := c.offset (launch i v) (precision i v)
  have g : n%2^k=z%2^k := by
    rw [←c.residue,c.band]
    intro r hr a
    rw [←e _ hr]
    refine (c.band ..).mp p r ?_ a
    rcases Nat.lt_or_eq_of_le l with t|t
    · have := c.decreasing t
      omega
    rw [←t];exact hr
  have d := c.offset_age (launch i v) (precision i v)
  have f : 2^k∣2^(precision i v) := Nat.pow_dvd_pow _ l
  rw [←Nat.add_mod_mod,g,Nat.add_mod_mod]
  unfold z
  rw [d]
  obtain ⟨s,h⟩ := f
  rw [h,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem placed (a : Nat) (u t : Word) :
    let p := limit a u
    launch a (u++true::t)%2^(p+1)=launch a u ∧
    launch a (u++true::t)%2^(p+2)=2^p*2+launch a u := by
  dsimp only
  have h := (Queue.range a u).2
  have g := Nat.two_pow_pos (limit a u)
  have e : body (true::t)=4*(1+2*body t)+2 := by rw [body];simp;omega
  rw [added,e,Nat.mul_add,←Nat.mul_assoc (2^_) 4,
    Nat.pow_add,Nat.pow_add,show 2^1=2 from rfl,show 2^2=4 from rfl]
  let z := 2^(limit a u)
  rw [show z*4*(1+2*body t)+z*2+launch a u=z*2*(2*(1+2*body t)+1)+launch a u by
    rw [Nat.mul_add (z*2),←Nat.mul_assoc (z*2) 2,Nat.mul_assoc z 2 2,show (2:Nat)*2=4 by decide];omega]
  constructor
  · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc (z*2) 2,Nat.mul_assoc z 2 2,
    Nat.add_assoc,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by unfold z;omega)]

theorem tailErased {t u : Word} (h : c.E+n=launch j (u++true::w))
    (q : Rightmost x (c.row n) (c.tap (limit j u+1)))
    (i : Nat) (v : Word) (l : v.length=u.length) :
    c.parse x i (v++true::t)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have e : ∀ r>c.tap (j+1),x r=c.row n r := by
    intro r f
    apply q.2
    rcases Nat.lt_or_eq_of_le (by unfold limit;omega : j+1≤limit j u+1) with a|a
    · exact Int.lt_trans (c.decreasing a) f
    rwa [←a]
  rcases Nat.lt_trichotomy i j with a|a|a
  · have f := sameLow (n:=n) (k:=i+1) p (by unfold precision;omega) (fun r b =>
      e r (Int.lt_trans (c.decreasing (by omega : i+1<j+1)) b))
    have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (aligned j (u++true::w))
    rw [h,digit,Nat.mod_eq_zero_of_dvd g] at f
    exact (Nat.ne_of_gt (Nat.two_pow_pos _)) f.symm
  · subst i
    have g : limit j v=limit j u := by rw [limit,limit,l]
    have b : limit j u+2≤precision j (v++true::t) := by
      rw [precision,limit,List.length_append];omega
    have d := sameLow p (by omega : limit j u+1≤precision j (v++true::t)) q.2
    rw [h,(placed ..).1,←g,(placed ..).1] at d
    apply q.1
    refine Eq.trans ((c.band ..).mp p _ (c.decreasing (by omega :
      limit j u+1<precision j (v++true::t))) (by unfold tap;omega)) ?_
    apply ((c.band ..).mp ((c.residue _ _ (limit j u+2)).mpr _)) _ (c.decrease _) (by unfold tap;omega)
    apply ForwardLoom.History.cancel (a:=c.E) (Nat.two_pow_pos _)
    obtain ⟨s,r⟩ := Nat.pow_dvd_pow 2 b
    rw [c.offset_age,h,r,Nat.mul_assoc,Nat.add_mul_mod_self_left,(placed ..).2,
      ←g,(placed ..).2,d]
  have f := sameLow (k:=j+1) p (by unfold precision;omega) e
  have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (aligned i (v++true::t))
  rw [h,digit,Nat.mod_eq_zero_of_dvd g] at f
  exact (Nat.ne_of_gt (Nat.two_pow_pos _)) f

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
