import Rule30.TwoSixValveArchiveReload

/-!
A completed record remains physically available during the
following dispatches. This includes all padding and arbitrarily
many higher digits, with no bound on either register.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Port Pass Machine Move Valid Write)
open Dual (offset Encodes Dispatch)
open Log (Entry address)
variable {m : Nat}

structure Holds (s : Board) (b e : Port) : Prop where
  grew : b.width≤e.width
  same : ∀ j, j<b.width → (s.after e.now).read j=(s.after b.now).read j

structure Earlier (s : Board) (u v : Machine m) : Prop extends Holds s u.port v.port where
  room : u.port.width≤offset v

variable {s t : Board} {b e f : Port} {w : List Nat}
variable {i j k x lag o : Nat} {mode : Mode} {a : Entry m} {p : Table m}
variable {u v q : Machine m}

theorem Holds.trans (l : Holds s b e) (r : Holds s e f) : Holds s b f :=
  ⟨Nat.le_trans l.grew r.grew,fun j g => (r.same j (Nat.lt_of_lt_of_le g l.grew)).trans (l.same j g)⟩

theorem Earlier.trans (l : Earlier s u v) (r : Earlier s v q) : Earlier s u q :=
  ⟨l.toHolds.trans r.toHolds,Nat.le_trans l.grew r.room⟩

theorem stable (h : Valid s b) (a : Write s b lag x e) : Holds s b e ∧ Valid s e := by
  obtain ⟨v,l,_⟩ := Move.result h a (by decide)
  refine ⟨⟨by omega,?_⟩,v⟩
  intro j r
  rw [←Pipe.read h.1,←Pipe.read h.1,Move.kept h a (by decide) r]

theorem pass (h : Valid s b) (a : Pass s b w e) : Holds s b e ∧ Valid s e := by
  induction a with
  | nil => exact ⟨⟨Nat.le_refl _,fun _ _ => rfl⟩,h⟩
  | cons r _ ih =>
    obtain ⟨x,y⟩ := stable h r
    obtain ⟨l,t⟩ := ih y
    exact ⟨x.trans l,t⟩

theorem flow (h : Valid s b) (a : Dual.Flow s o mode b x i k e) : Holds s b e := by
  induction a with
  | last r => exact (stable h r).1
  | more _ r _ ih =>
    obtain ⟨x,y⟩ := stable h r
    exact x.trans (ih y)

theorem earlier (g : Encodes s u a) (r : Dispatch s p u v) : Earlier s u v := by
  have h := g.record.choose_spec.1.valid
  have l := Dual.Pulse.layout g
  obtain ⟨_,_,_,_,y,t,rfl⟩ := r
  obtain ⟨x,w⟩ := pass h y
  exact ⟨x.trans (flow w t),by simp only [offset,address] at l ⊢;omega⟩

theorem saved (g : Encodes s u a)
    (e : ∀ i, i<u.port.width → t.read i=(s.after u.port.now).read i) :
    Saved t (Ray.ROM.length m) u.first (a.2.map Dual.symbol) := by
  have l := Dual.Pulse.layout g
  obtain ⟨w,h,y⟩ := g.record
  intro j f
  have b : address (Ray.ROM.length m) (u.first+j)+2<u.port.width := by
    rw [List.length_map] at f
    rw [offset,g.digits] at l
    unfold address at *
    omega
  rw [Log.cell,e _ (by omega),e _ (by omega),e _ b]
  change Log.cell (s.after u.port.now) _ _=_
  rw [y,h.tape.word (w.length+j) (by simp only [List.length_append];omega),
    List.getElem_append_right (by omega)]
  simp [Nat.add_sub_cancel_left]

end Rule30.Two.Six.Valve.Archive
