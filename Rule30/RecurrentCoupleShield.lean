import Rule30.RecurrentCoupleClock

/-!
Older addresses may already have independent changes. Agreement
on the left through offset 400 protects the new nonlinear contact.
The complete legal 102-cell packet is recovered before the long
wait. No constraints apply to the rest of the right context.
-/
namespace Rule30.Recurrent.Couple

def Shield (y : Row) (w : Bool) : Prop :=
  ∃ z, Live z w ∧ ∀ j ≤ (400:Int), y j = z j

variable {y z : Row} {w : Bool}

theorem Live.shield (a : Live y w) : Shield y w := ⟨_,a,fun _ _ => rfl⟩

theorem mark_eq {i j : Int} (a : y i = z i) (e : Pair) :
    mark y j e i = mark z j e i := by
  obtain ⟨u,v⟩ := e
  cases u <;> cases v <;> simp [mark,Dual.mark,toggle,a]

theorem Shield.marked (a : Shield y w) (e : Pair) : Shield (mark y (slot w) e) w := by
  obtain ⟨z,b,c⟩ := a
  exact ⟨_,b.marked e,fun i hi => mark_eq (c i hi) e⟩

theorem route_eq (h : ∀ j ≤ (400:Int), y j = z j) (w : Bool) (r : Bool)
    (i : Int) (hi : i ≤ 350) :
    sentRow y w r i = sentRow z w r i := by
  have a : Ruler.frame y (24-stage w) i = Ruler.frame z (24-stage w) i := by
    unfold Ruler.frame
    apply light_cone
    intro j _ hj
    exact h _ (by omega)
  cases r <;> simp [sentRow,Dual.mark,toggle,a]

theorem slot_bounds (w : Bool) : 63 ≤ slot w ∧ slot w ≤ 69 := by cases w <;> decide

theorem stored_eq (h : ∀ j ≤ (400:Int), y j = z j) (w : Bool) :
    stored y w = stored z w := by
  have := slot_bounds w
  rw [stored,stored,pair,pair,h _ (by omega),h _ (by omega)]

theorem Shield.read (a : Shield y w) (r : Bool) :
    sentRow y w r 38 = (law (stored y w) ^^ r) := by
  obtain ⟨z,b,c⟩ := a
  rw [route_eq c _ _ _ (by decide),stored_eq c,b.read]

def physical (y : Row) (w r : Bool) : Row := fun j => sentRow y w r (j-24)

theorem Shield.after (a : Shield y w) (r : Bool) :
    Ready (advanceRow (physical y w r) 32) (label (!(sentRow y w r 38))) := by
  obtain ⟨z,b,c⟩ := a
  obtain ⟨x,g,e,h,u,_,v⟩ := view_as b
  have prev := returned u e h r
  have eq (i : Int) (hi : i < 102) :
      advanceRow (physical y w r) 32 i = settled x e h r i := by
    change run (physical y w r) 392 (i-192) = run (emit x e h r) 392 (i-192)
    apply light_cone
    intro j _ hj
    rw [physical,route_eq c _ _ _ (by omega),v]
    simp
  rw [route_eq c _ _ _ (by decide),v]
  change Ready _ (label (!(emit x e h r 62)))
  rw [answer u,← raw_result u]
  constructor
  · intro i hi
    rw [eq _ (by omega),prev.base i hi]
  · intro i hi
    rw [prev.data _ hi,eq _ (by omega)]

theorem recover (z : Row) {g : Bool} (h : Ready (advanceRow z 32) (label (!g)))
    {n : Nat} (ok : Good n) :
    Ready (advanceRow z n) (label g) := by
  have l := ok.1
  have t := ok.2
  have u := h.after (n-32)
  have step : advance (label (!g)) (n-32) = label g := by
    cases g <;> apply Fin.ext <;> simp [label,advance] <;> omega
  have eq : advanceRow z n = frame (advanceRow z 32) (n-32) := by
    funext i
    unfold advanceRow frame
    rw [translate,← run_add]
    congr 1 <;> omega
  rwa [eq,← step]

theorem Shield.next (a : Shield y w) (r : Bool) {d : Nat} (ok : Good d) :
    Live (advanceContact y w r d) (!w) ∧
    stored (advanceContact y w r d) (!w) = source (law (stored y w) ^^ r) := by
  have u := recover _ (a.after r) ok
  have f := arrival (physical y w r) w ok
  simp only [physical,Int.add_sub_cancel] at f
  rw [← a.read]
  unfold advanceContact
  rw [f]
  exact ⟨⟨_,_,_,_,u,rfl⟩,ordinary_stored u _⟩

end Rule30.Recurrent.Couple
