import Rule30.HiddenTileIvyBudPhase

/-! A common pair of finite stationary words for each hold
capacity. One recognizes exhaustion. The other reports every
generated visit to the marked phase at its own exact date. -/
namespace Rule30.HiddenTile.Ivy.Bud.Block
open Twig (Strike)
open Literal (Pins)

variable {x : Row} {a b : Bool} {n k d j u : Nat}

theorem Loaded.reports (g : Loaded x n a b) (t : Nat) :
    activeWord (run x) (4*n) t ↔
      ∃k,t=length (4*n)*k ∧ Block.marked n a b (4*n+(4*k+3)) := by
  constructor
  · intro e
    have v := (Ready.positive g).mp ⟨_,e⟩
    have w : Willow.pair a b=recovered true :=
      (by decide : ∀j : Willow.Slot,product j=true → j=recovered true) _ v
    have h : Ready x (4*n) (recovered true) := by rw [←w];exact g
    obtain ⟨k,z⟩ := h.exactPhase e
    exact ⟨k,z,(g.allMarks k).mp (by rwa [←z])⟩
  rintro ⟨k,rfl,h⟩
  exact (g.allMarks k).mpr h

theorem Loaded.critical (g : Loaded x n true true) (k : Nat) (v : Strike d j) (l : u≤4*n) :
    activeWord (run x) (4*n) (length (4*n)*k) ∧
    alarm (veto x (4*n) k d j) (4*n) (length (4*n)*(k+1)) ∧
    alarm (swap x (4*n) k u) (4*n) (length (4*n)*(k+1)) ∧
    ∀t,length (4*n)*k≤t →
      ¬activeWord (veto x (4*n) k d j) (4*n) t ∧
      ¬activeWord (swap x (4*n) k u) (4*n) t := by
  have h : Ready x (4*n) (recovered true) := g
  have a : occupied x (4*n) k := by
    rw [h.occupied,state.constant]
    rfl
  have e := h.removed a v
  have z := h.suppressed k l
  exact ⟨h.active k,e.1,z.1,fun t p => ⟨e.2 t p,z.2 t p⟩⟩

theorem Loaded.breakAt (g : Loaded x n true false) (t : Nat) :
    run x (t+length (4*n)) 0≠run x t 0 ↔ sensitive t := by
  rw [Ready.edge g]
  change differs 0 2 t ↔ _
  simp [differs,sensitive,show Willow.older 0=false by rfl,show Willow.older 2=true by rfl,or_assoc]

theorem Loaded.saved (g : Loaded x n true false) (l : u≤4*n) :
    ∀v,activeWord (swap x (4*n) 0 u) (4*n) (length (4*n)*(1+v)) :=
  Ready.saved g rfl 0 l

theorem experiment (n : Nat) :
    ∃e : Encoding,Pins e ∧ ∀a b,
      let x := e.row (word n a b)
      Loaded x n a b ∧
      ((∃t,alarm (run x) (4*n) t) ↔ Halts CTS.next CTS.halted (CTS.initial source (word n a b))) ∧
      (∀t,matchParity (run x) (4*n) t ↔ responds (Willow.pair a b) t) ∧
      ((∃t,activeWord (run x) (4*n) t) ↔ Halts CTS.next target.marked (CTS.initial source (word n a b))) ∧
      (∀t,activeWord (run x) (4*n) t ↔
        ∃k,t=length (4*n)*k ∧ marked n a b (4*n+(4*k+3))) ∧
      (∀k,marked n a b (4*n+(4*k+3)) ↔ occupied x (4*n) (k+1)) ∧
      ((a || b)=true → ∀u,u≤4*n → queue n a b (2+u)=queued (run x) n u) := by
  obtain ⟨e,p,q⟩ := installation (4*n)
  refine ⟨e,p,fun a b => ?_⟩
  have g : Loaded (e.row (word n a b)) n a b := q _
  exact ⟨g,g.classify.1,Ready.parityAt g,g.classify.2.2,g.reports,
    fun k => (g.returned k).2,fun h _ => g.pending h⟩

end Rule30.HiddenTile.Ivy.Bud.Block
