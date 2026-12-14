import Rule30.Quad.AmpLayout

/-!
Varying the incoming address and the stored E value before the
write. For D=0, which includes all unallocated records, the E edit
is literally a single ray. The other D value has two extra code
bits. For both cases the entire future packet supply is unchanged.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Plan.Packed Glider
open Glider.Courier (Below)

def Op.change (g : Op) (v : Bool) : Op := ⟨g.d,g.e ^^ v,g.z⟩

def alter (x : Row) (j : Int) (d u v : Bool) : Row := fun i =>
  x i ^^ (if i=j then u else if i=j-4 then v else if i=j-5 ∨ i=j-7 then d && v else false)

variable {x y : Row} {j : Int} {g r : Op} {q : Bool} {w : List Op}

theorem alter_literal (x : Row) (j : Int) (v : Bool) :
    alter x j false false v=toggle x j false v := by
  funext i
  simp only [alter,toggle,Bool.false_and,ite_self]
  by_cases b : i=j-4
  · simp [b,show j-4≠j by omega]
  simp [b]

private theorem changeCheck (d e z v : Bool) :
    let g : Op := ⟨d,e,z⟩
    (g.change v).pack=g.pack ^^^
      (if v then if d then (2^10 ||| 2^9 ||| 2^7) else 2^10 else 0) := by
  decide +revert +kernel

private theorem portCheck (m : Fin 3) (q u : Bool) :
    mark m (q ^^ u)=mark m q ^^^ (if u then 2^0 else 0) := by decide +revert

theorem Armed.alter (h : Armed x j q g) (u v : Bool) :
    Armed (Amp.alter x j g.d u v) j (q ^^ u) (g.change v) := by
  obtain ⟨m,a⟩ := h.port
  constructor
  · refine ⟨m,?_⟩
    intro k hk
    rw [portCheck,Nat.testBit_xor,a _ hk,Amp.alter,if_neg (show j+↑k≠j-4 by omega),
      if_neg (show ¬(j+↑k=j-5 ∨ j+↑k=j-7) by omega)]
    cases u
    · simp
    rw [if_pos rfl,Nat.testBit_two_pow]
    simp [show j+↑k=j ↔ 0=k by omega]
  intro k hk
  have c := changeCheck g.d g.e g.z v
  rw [show (g.change v).pack=_ from c,Nat.testBit_xor,h.data _ hk,Amp.alter,if_neg (show j-14+↑k≠j by omega)]
  have e : j-14+↑k=j-4 ↔ 10=k := by omega
  have b : j-14+↑k=j-5 ∨ j-14+↑k=j-7 ↔ 9=k ∨ 7=k := by omega
  cases v <;> cases d : g.d <;> simp [e,b]
  · rw [show (1024:Nat)=2^10 by decide,Nat.testBit_two_pow]
  rw [show (1664:Nat)=2^10 ||| (2^9 ||| 2^7) by decide]
  simp only [Nat.testBit_or,Nat.testBit_two_pow]

set_option maxRecDepth 12000 in
private theorem check (d e z : Bool) (k : Fin 4) (t : Fin 8) :
    let g : Op := ⟨d,e,z⟩
    agree 2 (evolve (join 1 14 g.pack k.val) t.val)
      (evolve (Op.pack ⟨d,false,z⟩) t.val)=true := by
  cases d <;> cases e <;> cases z <;> decide +revert

private theorem pairAt (h : At x j g) (t : Nat) (a : t<8) :
    Has (frame x t) (j-14) 2 (evolve (Op.pack ⟨g.d,false,g.z⟩) t) := by
  unfold At at h
  have z := Glider.after (h.append (pairHas _ _)) t (m:=2) (by omega)
  have b := check g.d g.e g.z (pair x (j-14+↑(14:Nat))) ⟨t,a⟩
  exact z.replace (Nat.le_refl _) b

theorem At.isolated (h : At x j g) (v : Bool) (b : At y j (g.change v))
    (l : Below y x (j-14)) (t : Nat) (e : t≤8) : Below (frame y t) (frame x t) (j-14) := by
  induction t with
  | zero => rwa [origin,origin]
  | succ t ih =>
    have c := pairAt h t (by omega)
    have f := pairAt b t (by omega)
    have eq (k : Nat) (hk : k<2) := (f k hk).symm.trans (c k hk)
    have z := eq 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at z
    rw [add,add]
    exact (((ih (by omega)).next z).next (eq 1 (by decide))).tick.mono (by omega)

theorem Armed.isolated (h : Armed x j q g) (u v : Bool) (t : Nat) (e : t≤8) :
    Below (frame (Amp.alter x j g.d u v) t) (frame x t) (j-14) := by
  apply h.data.isolated v (h.alter u v).data _ t e
  intro k hk
  rw [Amp.alter,if_neg (by omega),if_neg (by omega),if_neg (by omega),Bool.xor_false]

theorem Station.alter (h : Station x j q g r) (u v : Bool) :
    Station (Amp.alter x j g.d u v) j (q ^^ u) (g.change v) r := by
  have d := h.armed.alter u v
  have z := h.armed.isolated u v 8 (Nat.le_refl _)
  exact ⟨d,d.send,(z _ (by omega)).trans h.second.gap,(z _ (by omega)).trans h.second.first,
    (z _ (by omega)).trans h.second.echo,(z _ (by omega)).trans h.second.second⟩

theorem Machine.alter (h : Machine x j q w) (u v : Bool) :
    Machine (frame (Amp.alter x j (head w).d u v) 8) (j-14)
      ((head w).next q ^^ u ^^ v) (w.drop 1) := by
  constructor
  · have a := (h.armed.alter u v).send
    simpa only [Op.change,Op.next,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using a
  intro k hk
  exact (h.armed.isolated u v 8 (Nat.le_refl 8) k hk).trans (h.next.ready _ hk)

end Rule30.Quad.Amp
