import Rule30.TagRelayApexSpoolRead

/-! FIFO transport of every occupied slot, up to and including the live
crossing that can select the next write. Intervening edits may insert or
suppress complete words, without changing the older enqueued digits. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

variable {x : Row} {i : Nibble} {e : Edits} {n k : Nat}

theorem limit (g : Prepared x i) (l : Legal e) (n : Nat) :
    (word i e n).length≤7 := (sense_word _ _ (valid g.2 l n)).2.2

theorem consume (g : Prepared x i) (l : Legal e) (h : word i e n≠[]) :
    word i e (n+1)=(word i e n).tail ++
      if Lamp.trace x e (Retry.tick n) 42512 then rules (cursor n) else [] := by
  rw [Lamp.sample,decision g l]
  cases z : word i e n with
  | nil => contradiction
  | cons b w => cases delivered x e n <;> simp [pop]

theorem later (g : Prepared x i) (l : Legal e) (a : k<(word i e n).length) :
    word i e (n+k)≠[] ∧ sent x e (n+k)=(word i e n)[k]?.getD false := by
  induction k generalizing n with
  | zero =>
    rw [Nat.add_zero,physical g l]
    cases z : word i e n with
    | nil => simp [z] at a
    | cons b w => exact ⟨by simp,rfl⟩
  | succ k ih =>
    rw [show n+k.succ=n+1+k by omega]
    have b : k<(word i e (n+1)).length ∧ (word i e (n+1))[k]?=(word i e n)[k+1]? := by
      rw [decision g l]
      cases z : word i e n with
      | nil => simp [z] at a
      | cons b w =>
        have h : k<w.length := by rw [z,List.length_cons] at a;omega
        cases delivered x e n <;> simp [pop,h,List.getElem?_append_left]
        omega
    rw [←b.2]
    exact ih b.1

/-- A bit read on the +795 data row is read again on the fixed head
column, then drives the append at that visit unless itself edited. -/
theorem fifo (g : Prepared x i) (l : Legal e) (k : Fin 7)
    (a : k.val<(word i e n).length) :
    let bit := Lamp.trace x e (541959*n+795) (dataSite (cursor n) k)
    let m := n+k.val
    Lamp.trace x e (541959*m+795) (-476)=bit ∧ sent x e m=bit ∧
    Lamp.trace x e (Retry.tick m) 42512=(e m).getD bit ∧
    word i e (m+1)=(word i e m).tail ++
      if (e m).getD bit then rules (cursor m) else [] := by
  have u := later g l a
  dsimp only
  rw [data g l,←u.2,consume g l u.1,Lamp.sample,selected_value,head g l,physical g l]
  cases z : word i e (n+k.val) with
  | nil => exact False.elim (u.1 z)
  | cons b w => exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every accepted appendant appears after the surviving prefix, and
each of its digits reaches the physical decision input on schedule. -/
theorem feedback (g : Prepared x i) (l : Legal e) (h : word i e n≠[])
    (b : delivered x e n=true) (d : Nat) (p : d<(rules (cursor n)).length) :
    ∃r : Fin 7,r.val=(word i e n).tail.length+d ∧
      r.val<size (cursor (n+1)) (Lamp.trace x e (541959*(n+1)+702)) ∧
      Lamp.trace x e (541959*(n+1)+795) (dataSite (cursor (n+1)) r)=
        (rules (cursor n))[d]?.getD false ∧
      sent x e (n+1+r.val)=(rules (cursor n))[d]?.getD false ∧
      word i e (n+1+r.val+1)=(word i e (n+1+r.val)).tail ++
        if (e (n+1+r.val)).getD ((rules (cursor n))[d]?.getD false)
          then rules (cursor (n+1+r.val)) else [] := by
  have c := consume g l h
  rw [Lamp.sample,b,if_pos rfl] at c
  have a : (word i e n).tail.length+d<(word i e (n+1)).length := by
    rw [c,List.length_append]
    omega
  let r : Fin 7 := ⟨_,Nat.lt_of_lt_of_le a (limit g l (n+1))⟩
  have f := fifo g l r (n:=n+1) a
  dsimp only at f
  have u : Lamp.trace x e (541959*(n+1)+795) (dataSite (cursor (n+1)) r)=
      (rules (cursor n))[d]?.getD false := by
    rw [data g l,c,List.getElem?_append_right (by change _≤_+d;omega)]
    change ((rules (cursor n))[_+d-_]?).getD false=_
    rw [Nat.add_sub_cancel_left]
  rw [u] at f
  exact ⟨r,rfl,by rw [length g l];exact a,u,f.2.1,f.2.2.2⟩

end Rule30.TagRelay.Apex.Pin.Spool
