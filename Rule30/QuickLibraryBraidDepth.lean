import Rule30.QuickLibraryBraidContact

/-!
On each finite input the successive restorations contain arbitrarily
long successful address computations. The first ray missed by a
restoration is a generated data bit. The address makes contact with
it within 384 more ticks, with exactly the same operation on every
visit. The data bit at contact alternates between visits.
-/
namespace Rule30.Quick.Seven.Library.Braid

variable {x : Row} {a : Bool} {s : Tape} {u : List Record}
  {j r : Int} {n k t : Nat} {d : Drive}

private theorem twice (h : Live x j a s 2) (f : s 0=(true,false)) (g : s 1=(true,false)) :
    moving x 384 (j-541)=(!a) := by
  have b := address_bit (((h.next (by decide)).1.next (by decide)).1.address)
  rw [←run_add,show j-82-82+7=j-541+↑(384:Nat) by omega,show skip s 1 0=s 1 by rfl,f,g] at b
  exact b.trans (by cases a <;> rfl)

theorem Live.reach (h : Live x j a s 2) (f : s 0=(true,false)) (g : s 1=(true,false))
    (lo : j-274≤r) (hi : r<j) : ∃ t<384, ∃ d, Contact x j r t d := by
  apply contact hi (j-541) (by omega)
  rw [twice (h.set false) f g,twice (h.set true) f g]
  decide

def origin (k : Nat) : Int := -274*↑k

/-- The index k is the number of completely recovered records before
the one containing the generated bit. -/
structure Site (x : Row) (s : Tape) (a : Bool) (n k : Nat) (r : Int) (t : Nat)
    (d : Drive) : Prop where
  length : n≤k
  position : origin k-274≤r
  short : t<384
  pulse : Flip x (interval n) r
  loaded : Loaded x 0 a s k
  touch : Contact (moving x (time k)) (origin k) r t d

theorem depth (a : Bool) (u : List Record) (le : u.length≤n) :
    ∃ k r t d, Site (machine.row (encode a u)) (pad u) a n k r t d := by
  rw [encoded]
  obtain ⟨r,_,hi,pulse⟩ := changes a (pad u) n
  let k := (-r-1).toNat/274
  have l : n≤k := by unfold k;omega
  have v (i : Nat) : skip (pad u) k i=(true,false) := by
    rw [skip,pad,List.getElem?_eq_none (by omega)]
    rfl
  have h := stage a (pad u) k 2
  have lo : origin k-274≤r := by unfold origin k;omega
  obtain ⟨t,lt,d,touch⟩ := h.reach (v 0) (v 1) lo (by unfold k;omega)
  exact ⟨k,r,t,d,l,lo,lt,pulse,loaded _ _ _,touch⟩

namespace Site

variable (h : Site x s a n k r t d)

include h

theorem far : r< -274*↑n := by
  have lo := h.length
  have hi := h.touch.lower
  unfold origin at hi
  omega

theorem operation : d.active := h.touch.reached

theorem repeated (m : Nat) :
    Contact (moving x (visit n m+time k)) (origin k) r t d :=
  h.touch.copy (h.pulse.returns _ m)

theorem address (m : Nat) :
    (!moving x (visit n m+time k) (origin k+7))=control a s k := by
  have hi := h.touch.lower
  rw [visit,h.pulse.returns _ m _ (by omega)]
  have u := address_bit (h.loaded.scan (Nat.le_refl k)).1.address
  rw [moving,show origin k+7+↑(time k)=reader 0 k+7 by unfold origin reader time;omega,
    u,Bool.not_not]

/-- At the first interaction, the address is the result of the prior
scan. Changing the address in a comparison row leaves all data up to
that interaction intact. The unmodified row realizes the selected
write. -/
theorem write (m : Nat) :
    let b := visit n m+time k
    let y := moving x b
    let w := pair (moving x (b+t)) r
    (∀ q, pair (moving (set y (origin k) q) t) r=w ∧
          pair (moving (set y (origin k) q) (t+1)) r=d.write q w) ∧
      pair (moving x (b+t+1)) r=d.write (control a s k) w := by
  simp only
  have z := h.repeated m
  rw [moving_add x (visit n m+time k) t,
    show visit n m+time k+t+1=visit n m+time k+(t+1) by omega,
    moving_add x (visit n m+time k) (t+1)]
  constructor
  · intro q
    exact ⟨Prod.ext (z.unchanged q t (by omega) _ (by omega))
      (z.unchanged q t (by omega) _ (by omega)),z.write _⟩
  rw [←h.address m]
  exact z.actual

/-- Each read uses the opposite datum on the next visit, at every
phase of the interaction, including the physical write. -/
theorem opposite (m v : Nat) :
    moving x (visit n (m+1)+time k+v) r=(!moving x (visit n m+time k+v) r) := by
  rw [show visit n (m+1)+time k+v=interval n+(visit n m+time k+v) by
    unfold visit;rw [Nat.succ_mul];omega]
  exact h.pulse.inverts _

theorem separated (m : Nat) :
    visit n m+time k+t+1<visit n (m+1)+time k := by
  have v := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤32+274*n)
  have lt := h.short
  unfold visit
  rw [Nat.succ_mul]
  unfold interval
  omega

end Site
end Rule30.Quick.Seven.Library.Braid
