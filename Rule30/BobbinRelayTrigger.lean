import Rule30.BobbinRelayField

/-!
All-tick equivalence with the five-rule fold. The disjunction with
the first conjunction is a theorem of the dynamics. The stream
of partial results appears only in specifications.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Gate
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word line)
open Quad.Command.BobbinStation.Bank
open Array.Source (exhausts)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def stamp (k : Nat) := 76027+208611*k
def Hits (w : Word) (k t : Nat) := letter w k=true ∧ (t=stamp k ∨ t=stamp k+period)
variable {x y : Row} {i : Value} {f : Station.Program} {p q b : Bool}
  {w : Word} {k t : Nat}

theorem wired (b : Bool) (k : Nat) :
    Wired (field b k) false (deck (program b k) 1) := by
  have h := (plate (op b k) k).round
  have u : program (op b k) k 0=false := by
    cases b <;> cases k <;> simp [program,op,repeatN,testAt] <;> omega
  have v : deck (program (op b k) k) 1=deck (program b k) 1 := by
    cases k
    · exact (rightDeck false 0).trans (rightDeck b 0).symm
    · rw [op,if_neg (by omega)]
  rw [u,show 0+1=1 by rfl,v] at h
  exact h.ring.base

theorem advanced (g : Clear (stream w p q) k) :
    let b := letter (stream w p q) k
    Station.Ready (run (model b k p q) 5525) (program b k) 1
      (Station.next (program b k 0) 0) := by
  let b := letter (stream w p q) k
  have v : program b k 0=(p && q) := by
    cases k
    · change program (p && q) 0 0=(p && q)
      exact now (p && q) 0
    · have a : (p && q)=false := g 0 (by omega)
      rw [a]
      cases b <;> simp [program,repeatN,testAt] <;> omega
  have e : code (false ^^ (p && q))=Station.next (program b k 0) 0 := by
    rw [v];cases (p && q) <;> rfl
  have a := restored (wired b k) p q
  rw [e] at a
  exact a

private theorem shiftFound (x : Row) (s t : Nat) :
    found (run x s) t ↔ found x (s+t) := by
  simp only [found,←run_add,Nat.add_assoc]

theorem compare (a : Station.Ready (run x 5525) f 1 (Station.next (f 0) i))
    (h : Station.Ready y f 0 i) (t : Nat) :
    (detector.fires (run x t) ↔ detector.fires (run y (64012+t))) ∧
    (found x t ↔ found y (64012+t)) := by
  by_cases l : t<5525
  · have u := Loop.beforeRestart a (by decide) l
    have v : ¬found y (64012+t) := by
      rw [h.vertical]
      rintro ⟨k,z,_⟩
      unfold anchor period at z
      omega
    exact ⟨iff_of_false (fun d => u (confirmed d)) (fun d => v (confirmed d)),iff_of_false u v⟩
  have e := h.advance
  have m : t=5525+(t-5525) := by omega
  have n : 64012+t=period+(t-5525) := by unfold period;omega
  rw [n,m,←shiftFound,←shiftFound,run_add,run_add y period,a.spatial,e.spatial,a.vertical,e.vertical]
  simp [show 5525+(t-5525)=t by omega]

theorem timing (k : Nat) : date k=64012+stamp k := by rw [tick];unfold stamp;omega

theorem report (g : Clear (stream w p q) k) (h : t≤stamp k+period) :
    (detector.fires (run (board w p q) t) ↔ Hits (stream w p q) k t) ∧
    (found (board w p q) t ↔ Hits (stream w p q) k t) := by
  let z := model (letter (stream w p q) k) k p q
  have a : detector.fires (run (board w p q) t) ↔ detector.fires (run z t) := by
    rw [fires,fires]
    exact forall_congr' fun i => imp_congr_right fun l =>
      imp_congr_right fun u => by rw [localRun g (by rw [cutoff];unfold stamp period at h;omega)]
  have b : found (board w p q) t ↔ found z t := by
    rw [found,found]
    exact forall_congr' fun i => imp_congr_right fun l => by
      rw [localRun g (by rw [cutoff];unfold sensor;unfold stamp period at h;omega)]
  obtain ⟨c,d⟩ := compare (advanced g) (plate _ _) t
  have e : 64012+t≤date k+period := by rw [timing];omega
  obtain ⟨u,v⟩ := Relay.window g e
  obtain ⟨r,s⟩ := Relay.report g e
  have m : Due (stream w p q) k (64012+t) ↔ Hits (stream w p q) k t := by
    rw [Due,Hits,timing,Nat.add_assoc];simp
  exact ⟨a.trans (c.trans (u.symm.trans (r.trans m))),b.trans (d.trans (v.symm.trans (s.trans m)))⟩

theorem first (g : First (stream w p q) k) :
    detector.fires (run (board w p q) (stamp k)) ∧
    (∀ t<stamp k,¬detector.fires (run (board w p q) t)) ∧
    found (board w p q) (stamp k) ∧ (∀ t<stamp k,¬found (board w p q) t) ∧
    detector.fires (run (board w p q) (stamp k+period)) ∧ found (board w p q) (stamp k+period) := by
  have a := report g.1 (t:=stamp k) (by omega)
  have b := report g.1 (Nat.le_refl _)
  have d : Hits (stream w p q) k (stamp k) := ⟨g.2,.inl rfl⟩
  have e : Hits (stream w p q) k (stamp k+period) := ⟨g.2,.inr rfl⟩
  refine ⟨a.1.mpr d,?_,a.2.mpr d,?_,b.1.mpr e,b.2.mpr e⟩
  · intro t l z
    have := ((report g.1 (t:=t) (by omega)).1.mp z).2
    omega
  intro t l z
  have := ((report g.1 (t:=t) (by omega)).2.mp z).2
  omega

theorem quiet (h : true∉stream w p q) (t : Nat) :
    ¬found (board w p q) t ∧ ¬detector.fires (run (board w p q) t) := by
  have g (i : Nat) : letter (stream w p q) i=false := by
    rw [letter]
    cases e : (stream w p q)[i]? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      exact False.elim (h (List.mem_iff_getElem?.mpr ⟨i,e⟩))
  have r : Clear (stream w p q) t := fun i _ => g i
  have s := report r (t:=t) (by unfold stamp;omega)
  rw [s.1,s.2]
  simp [Hits,g]

theorem physical (w : Word) (p q : Bool) :
    ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ detector.eventually (board w p q)) ∧
    ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ ∃ t,found (board w p q) t) := by
  have a : Array.Source.answer w p q=true ↔ true∈stream w p q := by
    cases p <;> cases q <;> simp [Array.Source.answer,stream,List.contains_iff_mem]
  rw [exhausts,a]
  by_cases h : true∈stream w p q
  · obtain ⟨k,g⟩ := choose h
    exact ⟨iff_of_true h ⟨_,(first g).1⟩,iff_of_true h ⟨_,(first g).2.2.1⟩⟩
  exact ⟨iff_of_false h (fun ⟨t,z⟩ => (quiet h t).2 z),
    iff_of_false h (fun ⟨t,z⟩ => (quiet h t).1 z)⟩

theorem fixed :
    ∃ e : Encoding,∃ c : Nat,∀ w p q,
      e.row (p::q::w)=board w p q ∧ (e.data (p::q::w)).length≤c+208611*w.length ∧
      ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ detector.eventually (e.row (p::q::w))) ∧
      ((∃ t,line source (Array.Source.tape w p q) t=[]) ↔ ∃ t,found (e.row (p::q::w)) t) := by
  obtain ⟨e,c,z⟩ := common
  refine ⟨e,c,fun w p q => ⟨(z w p q).1,(z w p q).2,?_⟩⟩
  rw [(z w p q).1]
  exact physical w p q

end Rule30.ForwardLoom.Bobbin.Relay.Gate
