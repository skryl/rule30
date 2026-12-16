import Rule30.CyclicScanTempoGate

/-! At the generated contact row all four assignments remain legal.
One site selects the arrival date, one site supplies an independent veto. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def assign (x : Row) (b : Int) (v a : Bool) : Row := fun i =>
  if i=b+6 then v else if i=b+24 then a else x i

def send (a : Bool) := if a then early else late
def delay (a : Bool) := if a then 49 else 62

variable {x : Row} {b : Int} {v a : Bool}

theorem Face.lower (h : Face x b v a) : Lower x b 1 := by
  intro i
  rw [h.below _ (by omega),west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.lower]

theorem Face.pins (h : Face x b v a) : x (b+6)=v ∧ x (b+24)=a := by
  constructor
  · rw [h.below _ (by omega),west,show b+6=b+1+↑(5:Nat) by omega,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
    cases v <;> decide
  obtain ⟨u,l,w⟩ := h.above
  have q := w 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [q]
  simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl <;> cases a <;> decide

theorem Face.set (h : Face x b v a) (w c : Bool) : Face (assign x b w c) b w c := by
  constructor
  · have perm : ∀ v w : Bool, ∀ i : Fin 23,
      (bank w).testBit i.val=if i.val=5 then w else (bank v).testBit i.val := by decide
    intro i l
    by_cases k : i≤b
    · rw [assign,if_neg (by omega),if_neg (by omega),h.below _ l,west,west,lay,lay,
        if_pos k,if_pos k]
    obtain ⟨j,q,rfl⟩ : ∃ j : Nat, j<23 ∧ i=b+1+↑j :=
      ⟨(i-b-1).toNat,by omega,by omega⟩
    rw [assign,if_neg (by omega : b+1+↑j≠b+24),h.below _ l,west,west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
    rw [perm v w ⟨j,q⟩]
    simp only [show b+1+↑j=b+6 ↔ j=5 by omega]
  obtain ⟨u,l,f⟩ := h.above
  have perm : ∀ a c : Bool, ∀ i : Fin 8,
      (u+c.toNat).testBit i.val=if i.val=0 then c else (u+a.toNat).testBit i.val := by
    simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl <;> decide
  refine ⟨u,l,?_⟩
  intro i q
  rw [assign,if_neg (by omega),f _ q,perm a c ⟨i,q⟩]
  simp only [show b+24+↑i=b+24 ↔ i=0 by omega]

theorem Face.single (h : Face x b v a) :
    assign x b (!v) a=CyclicBank.edit x (b+6) ∧
    assign x b v (!a)=CyclicBank.edit x (b+24) := by
  obtain ⟨p,q⟩ := h.pins
  constructor <;> funext i <;> rw [assign,CyclicBank.edit]
  all_goals
    by_cases l : i=b+6
    · rw [l,p];simp [show b+6≠b+24 by omega]
    by_cases k : i=b+24
    · rw [k,q];simp [show b+24≠b+6 by omega]
    simp [l,k]

theorem Face.active (h : Face x b false a) : (send a).holds x b := by
  obtain ⟨u,l,f⟩ := h.above
  have t : ∃ z∈(send a).free, (send a).val z=2^23*(u+a.toNat)+bank false := by
    simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl <;> cases a <;> decide
  obtain ⟨z,s,w⟩ := t
  refine ⟨z,s,?_⟩
  intro i l
  have r : (send a).width=31 := by cases a <;> rfl
  rw [r] at l
  rw [w,Nat.testBit_two_pow_mul_add _ (by decide : bank false<2^23)]
  split
  · rw [h.below _ (by omega),west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
  rw [show b+1+↑i=b+24+↑(i-23:Nat) by omega,f _ (by omega)]

theorem Face.packet (h : Face x b false a) :
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.trace x b 1 (delay a) ∧ Pulse (run x (delay a)) b := by
  cases a
  · have g := verified h.lower (show late.holds x b from h.active) late_checked
    exact ⟨g.1,g.1.2.phase (by decide),g.2⟩
  have g := verified h.lower (show early.holds x b from h.active) early_checked
  exact ⟨g.1,g.1.2.phase (by decide),g.2⟩

theorem Face.block (h : Face x b true a) : Off x b := by
  have p : veto.holds x b := by
    refine ⟨27,by decide,?_⟩
    intro i l
    change i<11 at l
    rw [h.below _ (by omega),west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
    exact (show ∀ i : Fin 11, (veto.val 27).testBit i.val=(bank true).testBit i.val by
      decide) ⟨i,l⟩
  exact (Coupler.closed h.lower p veto_checked).1

end Rule30.CyclicScan.Tempo
