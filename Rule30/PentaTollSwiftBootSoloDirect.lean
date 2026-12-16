import Rule30.PentaTollSwiftBootSoloFIFO

/-! A direct two-element test with a single physical cell per
input and equally spaced pulses. The unused high-phase destinations
are 3 and 1. Every visited transition still opens the low phase. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Direct
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

/-- Bit i of the constant is at site 220+i. The two variable sites
are 220 itself and site 237, both in positive polarity. -/
def patch (b : Bool) := List.ofFn (fun i : Fin 17 =>
  if i.val=16 then b else (0xF2E : Nat).testBit (i.val+1))
def row (a b : Bool) := direct.raw a (patch b)

def Test := ∀a b : Bool,
  let y := direct.trial 3 a (patch b)
  seen y 1=b ∧ seen y 2=a ∧ seen y 3=b
def Next := ∀a b : Bool,seen (direct.trial 4 a (patch b)) 4=true

theorem first (a b : Bool) : row a b 220=a := direct.start a (patch b)

theorem east (a b : Bool) (i : Int) (l : 220<i) :
    row a b i=if i=237 then b else
      if i≤237 then (0xF2E : Nat).testBit (i-220).toNat else false := by
  rw [row,Profile.raw,direct.installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,
    if_neg (by omega),if_neg (by omega)]
  by_cases t : i≤237
  · rw [dif_pos (by simp [patch];omega),if_pos t]
    simp only [patch,List.getElem_ofFn]
    simp only [show ((i-221).toNat=16) ↔ i=237 by omega,
      show (i-221).toNat+1=(i-220).toNat by omega]
  rw [dif_neg (by simp [patch];omega),if_neg (by omega),if_neg t]

theorem second (a b : Bool) : row a b 237=b := by
  rw [east _ _ _ (by decide),if_pos rfl]

theorem aSite (b : Bool) (i : Int) : row false b i≠row true b i ↔ i=220 :=
  direct.isolated (patch b) i

theorem bSite (a : Bool) (i : Int) : row a false i≠row a true i ↔ i=237 := by
  by_cases l : 220<i
  · rw [east _ _ _ l,east _ _ _ l]
    split <;> simp_all
  have e : row a false i=row a true i := by
    by_cases g : i<220
    · exact direct.western a a (patch false) (patch true) 0 0 i g
    rw [show i=220 by omega,first,first]
  rw [e]
  simp;omega

theorem Test.trace (h : Test) (a b : Bool) :
    seen (row a b) 0=a ∧ seen (row a b) 1=b ∧ seen (row a b) 2=a ∧ seen (row a b) 3=b := by
  have v := h a b
  dsimp only at v
  rw [direct.finite 3 _ _ 1 (by decide),direct.finite 3 _ _ 2 (by decide),
    direct.finite 3 _ _ 3 (by decide)] at v
  exact ⟨first a b,v⟩

theorem Test.returns (h : Test) (a b : Bool) : Attached (row a b) 2 2 := by
  obtain ⟨u,v,r,s⟩ := h.trace a b
  intro j l
  have w : emit (row a b) j=seen (row a b) j := (direct.signals a (patch b) j).1
  rw [w]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact r.trans u.symm
  exact s.trans v.symm

theorem Test.rotate (h : Test) (a b : Bool) :
    let x := row a b
    queue x 2 0=[a,b] ∧ queue x 2 1=[b,a] ∧ queue x 2 2=[a,b] ∧
      run x 139074 220=run x 349 (-1) ∧ run x 208611 220=run x 69886 (-1) := by
  obtain ⟨u,v,r,s⟩ := h.trace a b
  have d := h.returns a b
  have t (j : Nat) (l : j≤2) : queue (row a b) 2 j=[seen (row a b) j,seen (row a b) (j+1)] := by
    rw [d.known (by decide) j l]
    rfl
  exact ⟨(t 0 (by decide)).trans (by rw [u,v]),(t 1 (by decide)).trans (by rw [v,r]),
    (t 2 (by decide)).trans (by rw [r,s]),d 0 (by decide),d 1 (by decide)⟩

theorem Test.third (h : Test) (q : Next) (a b : Bool) : Attached (row a b) 2 3 ↔ a=true := by
  have f : seen (row a b) 4=true :=
    (direct.finite 4 a (patch b) 4 (by decide)).symm.trans (q a b)
  have g : emit (row a b) 2=a := (direct.signals a (patch b) 2).1.trans (h.trace a b).2.2.1
  constructor
  · intro e
    exact g.symm.trans ((e 2 (by decide)).symm.trans f)
  intro e j l
  by_cases u : j<2
  · exact h.returns a b j u
  rw [show j=2 by omega]
  exact f.trans (g.trans e).symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Direct
