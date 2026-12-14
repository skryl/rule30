import Rule30.Quad.GliderBranchProgram

/-! Observe the running counter inside a finite segment. The
continuation starts below all cells read in these observations. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet
open Tally (Bank Pending Visit deck)

variable {x y : Row} {j k : Int} {q a b z : Bool} {p : Tally.Program}
variable {w : Block} {gs : Program} {i m n : Nat}

theorem Entry.pending (h : Entry x j q p)
    (e : (q.toNat : Int)+Tally.count p i=↑n) :
    Pending (frame x (baseTime i)) (edge j i) n (deck (Tally.tail p i)) := by
  obtain ⟨u,v⟩ := h.pass i
  have f : lead q+Tally.elapsed p i=baseTime i+46*n := by
    have := Tally.offset p i
    unfold lead baseTime;omega
  rw [f] at u v
  have c := h.store.tail.drop (2*i)
  rw [rest,Tally.deck_rest,show j-994-2524-2524*↑(2*i)=edge j i by unfold edge;omega] at c
  constructor
  · exact (follow c (t:=baseTime i) (fun k hk => u k (by omega))).align (by unfold baseTime;omega)
  · intro k hk
    rw [←add,Table.line_eq (s:=76+(baseTime i+k)) (by unfold baseTime;omega)]
    exact u _ (by omega)
  rw [←add]
  exact v.mark

theorem copyVisit (h : Visit y j a b z) (g : ∀ i≥k,x i=y i) (fit : k≤j-1381) :
    Visit x j a b z := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [g _ (by omega),g _ (by omega)]
    exact h.original
  · rw [same g 2 _ (by omega),same g 2 _ (by omega)]
    exact h.zero
  · rw [same g 1081 _ (by omega)]
    exact h.writes.upper
  · rw [same g 1081 _ (by omega)]
    exact h.writes.lower
  · rw [same g 1081 _ (by omega)]
    exact h.writes.check
  rw [same g 1082 _ (by omega)]
  exact h.reads

theorem Machine.base (h : Machine x j q (.compare w::gs)) :
    Courier.Below x (arithmetic j w (load (j-↑(6766+5048*w.length:Nat)) gs)) j := h.lower

theorem Machine.activate (h : Machine x j q (.compare w::gs)) :
    let y := frame x (headTime q)
    y (j-992)=q ∧ y (j-1051)=q ∧ y (j-1083)=q ∧
    Tally.Mark (frame x (lead q)) (j-3518) false := by
  obtain ⟨a,g⟩ := model h.base h.port
  have c := a.start.2
  have f : cut j w≤j-3518 := by unfold cut edge;omega
  dsimp only
  rw [same g (headTime q) _ (by omega),same g (headTime q) _ (by omega),
    same g (headTime q) _ (by omega),show j-992=j-994+2 by omega,
    show j-1051=j-994-2524+2467 by omega,show j-1083=j-994-2524+2435 by omega]
  refine ⟨c.mark.bits.2.2,c.bank.first.active.2,c.bank.first.active.1,?_⟩
  intro i hi
  rw [same g (lead q) _ (by omega)]
  exact a.counted.2.mark _ hi

theorem Machine.marker (h : Machine x j q (.compare w::gs)) (hi : i≤w.length) :
    Tally.Mark (frame x (lead q+Tally.elapsed (Tally.program w) i)) (edge j i) false := by
  obtain ⟨a,g⟩ := model h.base h.port
  intro l hl
  rw [same g _ _ (by unfold cut edge;omega)]
  exact (a.pass i).2.mark _ hl

theorem Machine.visit (h : Machine x j q (.compare w::gs)) (hi : i<w.length)
    (e : (q.toNat : Int)+Tally.count (Tally.program w) i=↑n)
    (probe : w[i].first=.probe a b) (hm : m≤n) :
    Visit (frame x (baseTime i+46*m)) (edge j i) a b (m==n) := by
  obtain ⟨d,g⟩ := model h.base h.port
  apply copyVisit _ (same g _) (by unfold cut edge;omega)
  rw [add]
  apply (d.pending e).visit _ hm
  change (Tally.program w i).first=.probe a b
  rwa [Tally.program,dif_pos hi]

end Rule30.Quad.Glider.Branch
