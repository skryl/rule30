import Rule30.DoubleLiveRouteMixTape

/-!
Reading a whole program line, both possible successors and the
geometric branch bit, from literal Rule 30 windows. A halt header
is sampled only for the label actually visited. Other table entries
are present even on paths that never visit those labels.
-/
namespace Rule30.Two.Mix
open Quotient Double.Live

variable {count m n t r x : Nat} {p : Program (Fin count)} {z : Row}
  {q : Fin count} {u : Order (Fin count)}

def launch (m t : Nat) (q : Fin count) := 128*head m t q
def marker (z : Row) := run z 58 1
def direction (z : Row) := run z (128+58) 1
def lamp (b : Bool) (z : Row) (q : Fin count) :=
  run z (128*(q.val+2)+(if b then 58 else 122)) 1

def choose (fallback : Fin count) (z : Row) (b : Bool) : Fin count :=
  ((List.finRange count).find? (lamp b z)).getD fallback

def decode (q : Fin count) (z : Row) : Option (Order (Fin count)) :=
  if marker z then none
  else some ⟨if direction z then 1 else 2,if direction z then 2 else 1,
    choose q z true,choose q z false⟩

theorem Ready.header (b : Ready p m n z) (g : t<horizon count m) (q : Fin count)
    {i : Nat} (l : i<count+2) :
    run (run z (launch m t q)) (128*i+58) 1=(Mix.header (p q) i).first ∧
    run (run z (launch m t q)) (128*i+122) 1=(Mix.header (p q) i).second := by
  have h := b.tap (head m t q+i)
  rw [header_at p n q g l,Nat.mul_add] at h
  simpa only [launch,← run_add,← Nat.add_assoc] using h

theorem Ready.marker (b : Ready p m n z) (g : t<horizon count m) (q : Fin count) :
    Mix.marker (run z (launch m t q))=(p q).isNone := (b.header g q (by omega : 0<count+2)).1

theorem Ready.halt (b : Ready p m n z) (g : t<horizon count m) (q : Fin count) :
    Halve.alarm.fires (run z (launch m t q+59)) ↔ p q=none := by
  rw [launch,b.pulse]
  have h := header_at p n q g (by omega : 0<count+2)
  rw [Nat.add_zero] at h
  rw [h]
  cases p q <;> simp [Mix.header]

theorem Ready.direction (b : Ready p m n z) (g : t<horizon count m) (h : p q=some u) :
    Mix.direction (run z (launch m t q))=decide (u.d=1) := by
  have e := (b.header g q (by omega : 1<count+2)).1
  rw [h] at e
  exact e

theorem Ready.lamp (b : Ready p m n z) (g : t<horizon count m) (h : p q=some u)
    (ok : Bool) (i : Fin count) :
    Mix.lamp ok (run z (launch m t q)) i=decide (i=u.exit ok) := by
  have e := b.header g q (show i.val+2<count+2 by omega)
  rw [h] at e
  simp [Mix.header,Fin.val_inj] at e
  cases ok
  · exact e.2
  exact e.1

theorem Ready.chosen (b : Ready p m n z) (g : t<horizon count m) (h : p q=some u)
    (ok : Bool) :
    choose q (run z (launch m t q)) ok=u.exit ok := by
  rw [choose]
  cases v : (List.finRange count).find? (Mix.lamp ok (run z (launch m t q))) with
  | none =>
    have mem : u.exit ok∈List.finRange count :=
      List.mem_iff_getElem.mpr ⟨(u.exit ok).val,by simp,by simp⟩
    exact False.elim (List.find?_eq_none.mp v _ mem (by rw [b.lamp g h];simp))
  | some i =>
    exact of_decide_eq_true ((b.lamp g h ok i).symm.trans (List.find?_some v))

theorem Ready.decoded (b : Ready p m n z) (a : Mixed p)
    (g : t<horizon count m) (q : Fin count) :
    decode q (run z (launch m t q))=p q := by
  rw [decode,b.marker g]
  cases h : p q with
  | none => rfl
  | some u =>
    rw [b.direction g h,b.chosen g h,b.chosen g h]
    have e := a q u h
    cases u
    simp only at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

def offset (r d : Nat) := 2*r+(if d=1 then 0 else 1)
def branch (r d : Nat) (z : Row) := run z (128*offset r d+58) 1

theorem At.in_range (w : At m n x r) (d : Nat) : offset r d<stretch m := by
  have := w.limit
  have := enough m
  unfold offset;split <;> omega

theorem At.ruler (w : At m n x r) {d : Nat} (l : d=1 ∨ d=2) :
    Mix.ruler m (size m n+offset r d)=decide (x%(d+1)=0) := by
  have y := w.in_range d
  rw [Mix.ruler,size,Nat.mul_add_mod,Nat.mod_eq_of_lt y,
    Nat.mul_add_div (show 0<stretch m from positive m m.log2),Nat.div_eq_of_lt y,Nat.add_zero]
  have f : offset r d/2=r := by unfold offset;split <;> omega
  have e : offset r d%2+2=d+1 := by unfold offset;split <;> omega
  rw [f,e,← show unit m r*x=stretch m*n from w.amount,Nat.mul_div_cancel_left _ (positive _ _)]

theorem Ready.choice (b : Ready p m n z) (a : Mixed p) (g : t<horizon count m)
    (h : p q=some u) (w : At m n x r) :
    branch r u.d (run z (tick count m t false (size m n)))=u.accept x := by
  have f : size m n+offset r u.d<width m := by
    have := w.in_range u.d
    have := room b.fit
    omega
  have e := (b.tap (slot count m t false (size m n+offset r u.d))).1
  rw [data_at p n g false f] at e
  rw [branch,← run_add,show tick count m t false (size m n)+(128*offset r u.d+58)=
      128*slot count m t false (size m n+offset r u.d)+58 by unfold tick slot;omega,e]
  exact w.ruler (by rcases a _ _ h with h|h <;> simp [h.1])

theorem Ready.dispatch (b : Ready p m n z) (a : Mixed p) (g : t<horizon count m)
    (h : p q=some u) (w : At m n x r) :
    let selected := branch r u.d (run z (tick count m t false (size m n)))
    choose q (run z (launch m t q)) selected=(next p (q,x)).1 := by
  dsimp only
  rw [b.choice a g h w,b.chosen g h]
  simp only [next,h,Order.eval,Order.exit]
  split <;> rfl

end Rule30.Two.Mix
