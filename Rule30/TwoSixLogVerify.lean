import Rule30.TwoSixLogAudit

/-!
A single check at arbitrary times without supplying the input,
table, instruction number or elapsed time. The root candidate
comes from the first record in the observed log. To bind it to
this installation, compare one finite moving interval at the
age forced by the two support widths. Disjointness of the short
encodings rules out spurious roots even between instructions.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board Calibrated)

def Match (a b : Board) :=
  a.width=b.width ∧ ∀ i≤a.width, a.row (14-↑i)=b.row (14-↑i)

def root {m : Nat} (s : Board) (p : Table m) (a : Entry m) :=
  let u := setup (table p) (raw a)
  Match (u.after ((s.width-u.width)/2)) s

def accepts (s : Board) :=
  ∃ m, ∃ p : Table m, ∃ a : Entry m, arity s=m ∧ Ray.ROM.decode s.read m=p ∧
    valid a ∧ root s p a ∧ claim p a s

variable {m : Nat} {p : Table m} {s t : Board} {a : Entry m}

theorem exact_match (h : Calibrated s) (g : Calibrated t) (e : Match s t) : s=t := by
  have w := e.1
  have r : s.row=t.row := by
    funext j
    by_cases hi : 14<j
    · rw [h.empty _ hi,g.empty _ hi]
    by_cases lo : j<14-↑s.width
    · obtain ⟨i,b,c⟩ := h.endAt
      obtain ⟨k,d,f⟩ := g.endAt
      rw [c.2 _ (by omega),f.2 _ (by omega)]
    have u := e.2 (14-j).toNat (by omega)
    rw [show (14:Int)-↑(14-j).toNat=j by omega] at u
    exact u
  cases s;cases t;congr

theorem calibration_at (h : Loaded s p a) : Calibrated s := by
  obtain ⟨_,_,g⟩ := h.data.old
  exact g.good

theorem root_at (p : Table m) (a : Entry m) (t : Nat) :
    root ((setup (table p) (raw a)).after t) p a := by
  let s := setup (table p) (raw a)
  have e : ((s.after t).width-s.width)/2=t := by
    simp only [Board.after,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  change Match (s.after (((s.after t).width-s.width)/2)) (s.after t)
  rw [e];exact ⟨rfl,fun _ _ => rfl⟩

theorem root_eq {k : Nat} {q : Table k} {b : Entry k} {u : Nat}
    (h : valid a) (g : valid b)
    (e : root ((setup (table p) (raw a)).after u) q b) :
    setup (table p) (raw a)=setup (table q) (raw b) := by
  have l := calibration_at (origin p a h)
  have w := calibration_at (origin q b g)
  let r := setup (table p) (raw a)
  let z := setup (table q) (raw b)
  let age := ((r.after u).width-z.width)/2
  have m : z.after age=r.after u := exact_match (w.after age) (l.after _) e
  exact (Ray.Field.separate l w (t:=u) (u:=age) (congrArg Board.row m.symm)).2

theorem sound (p : Table m) (c : Ray.State m) (t : Nat) (h : accepts ((install p c).after t)) :
    Halts (Two.step p) (Two.stopped p) c := by
  obtain ⟨k,q,b,a₁,a₂,v,e,g⟩ := h
  clear a₁ a₂
  have b0 := root_eq (p:=p) (u:=t) (valid.initial c) v e
  have a := initial p c
  have z := origin q b v
  change install p c=setup (table q) (raw b) at b0
  rw [←b0] at z
  have u := a.arity.symm.trans z.arity
  subst k
  have f := a.table.symm.trans z.table
  subst q
  have r := a.data.read.symm.trans z.data.read
  subst b
  exact (Finite.equivalent p c).mpr (claim_sound g)

theorem complete (p : Table m) (c : Ray.State m)
    (h : Halts (Two.step p) (Two.stopped p) c) : ∃ t, accepts ((install p c).after t) := by
  obtain ⟨k,l⟩ := (Finite.equivalent p c).mp h
  have e := (initial p c).trajectory k
  rw [(initial p c).physical] at e
  exact ⟨time (install p c) k,m,p,Finite.initial c,e.arity,e.table,valid.initial c,
    root_at p _ _,claim_at p c k l⟩

theorem verified (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ t, accepts ((install p c).after t) :=
  ⟨complete p c,fun ⟨t,h⟩ => sound p c t h⟩

end Rule30.Two.Six.Log
