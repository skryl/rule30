import Rule30.PentaTollSwiftBootFIFOStorage

/-! Separate hypotheses for the finite raw measurements. A shared
single marker at 225 or 233 selects the second bit independently
of the initial site 220. The first three readings suffice to force
a route through the physical east. The fourth is an explicit test
of the next repeated return. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
open EyeLatch (Trail)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def tag (c : Bool) := List.ofFn (fun i : Fin 13 => decide (i.val=if c then 12 else 4))
def Across := ∀b c : Bool,
  let x := trial false 3 b (tag c)
  seen x 1=c ∧ seen x 2=b ∧ seen x 3=true

theorem place (b c : Bool) (i : Int) (l : 220<i) :
    raw b (tag c) i=decide (i=if c then 233 else 225) := by
  rw [raw,installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,if_neg (by omega),
    if_neg (by omega)]
  split
  · simp only [tag,List.getElem_ofFn]
    cases c <;> simp <;> omega
  rename_i h
  rw [tag,List.length_ofFn] at h
  cases c <;> simp <;> omega

theorem Across.trace (h : Across) (b c : Bool) :
    seen (raw b (tag c)) 1=c ∧ seen (raw b (tag c)) 2=b ∧ seen (raw b (tag c)) 3=true := by
  have a := h b c
  dsimp only at a
  rw [finite false 3 _ _ 1 (by decide),finite false 3 _ _ 2 (by decide),
    finite false 3 _ _ 3 (by decide)] at a
  exact a

theorem Across.first (h : Across) (c : Bool) : Paired (tag c) c 1 := by
  intro b
  refine ⟨(h.trace b c).1,(criterion (armed false b (tag c)) _ _).mpr ?_⟩
  intro k l
  obtain rfl : k=0 := by omega
  exact (h.trace b c).2.1.trans (start false b (tag c)).symm

theorem Across.second (h : Across) (c : Bool) : Paired (tag c) c 2 ↔ c=true := by
  constructor
  · intro u
    have e := u.read false 3 (by decide)
    exact e.symm.trans (h.trace false c).2.2
  intro e b
  refine ⟨(h.trace b c).1,(criterion (armed false b (tag c)) _ _).mpr ?_⟩
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (h.trace b c).2.1.trans (start false b (tag c)).symm
  exact (h.trace b c).2.2.trans ((h.trace b c).1.trans e).symm

theorem Across.path (h : Across) (c : Bool) :
    let x := raw false (tag c)
    let y := raw true (tag c)
    (∀i : Int,i≤220 → run x 417222 i=run y 417222 i) ∧
      ∃z : Int,221≤z ∧ z≤417442 ∧ Trail x y 220 417222 z ∧
        Trail (run x 417222) (run y 417222) z 417222 220 :=
  ⟨(h.first c).shared 1 (by decide) (by decide),(h.first c).storage 1 (by decide) (by decide)⟩

def echo := List.ofFn (fun i : Fin 25 => decide (i.val=12 ∨ i.val=24))
def EchoTest := ∀b : Bool,∀j,j≤3 → seen (trial false 3 b echo) j=b

theorem EchoTest.copies (h : EchoTest) (b : Bool) : Attached false (raw b echo) 1 3 := by
  apply (criterion (armed false b echo) _ _).mpr
  intro k l
  have a (j : Nat) (u : j≤3) : seen ((rig false).row (b::echo)) j=b :=
    (finite false 3 b echo j u).symm.trans (h b j u)
  exact (a _ (by omega)).trans (a _ (by have := Nat.div_le_self k (width false);omega)).symm

theorem EchoTest.physical (h : EchoTest) (b : Bool) (k : Nat) (l : k<3) :
    let x := raw b echo
    run x (417222*(1+k)) 220=run x (69889+417222*k) (-1) ∧
    run x (69889+417222*(1+k)) (-1)=b := by
  have a := h.copies b k l
  rw [pulse,when,width] at a
  simp only [Bool.false_and,Bool.false_eq_true,if_false,Nat.div_one] at a
  exact ⟨a,(taps (armed false b echo) (1+k)).2.2.trans
    ((finite false 3 b echo (1+k) (by omega)).symm.trans (h b _ (by omega)))⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
