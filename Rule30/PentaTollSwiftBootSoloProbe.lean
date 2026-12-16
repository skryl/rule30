import Rule30.PentaTollSwiftBootSoloRoute

/-! An independently writable second cell at an arbitrary positive
distance. An exact pickup table forces dependence on this remote cell
and fixes the route across the two intervening turns. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

structure Probe where
  base : Nat
  offset : Nat
  pos : 0<offset

namespace Probe

variable (p : Probe)

/-- Bit i of base occupies site 220+i strictly between the two operands. -/
def body (b : Bool) := List.ofFn (fun i : Fin p.offset =>
  if i.val+1=p.offset then b else p.base.testBit (i.val+1))

def load (a b : Bool) := direct.raw a (p.body b)
def Check (n : Nat) (f : Bool → Bool → Nat → Bool) :=
  ∀a b,∀j,j≤n → seen (direct.trial n a (p.body b)) j=f a b j

theorem first (a b : Bool) : p.load a b 220=a := direct.start a (p.body b)

theorem east (a b : Bool) (i : Int) (l : 220<i) :
    p.load a b i=if i=220+↑p.offset then b else
      if i≤220+↑p.offset then p.base.testBit (i-220).toNat else false := by
  rw [load,Profile.raw,direct.installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,
    if_neg (by omega),if_neg (by omega)]
  by_cases t : i≤220+↑p.offset
  · rw [dif_pos (by simp [body];omega),if_pos t]
    simp only [body,List.getElem_ofFn,show (i-221).toNat+1=(i-220).toNat by omega,
      show ((i-220).toNat=p.offset) ↔ i=220+↑p.offset by omega]
  rw [dif_neg (by simp [body];omega),if_neg (by omega),if_neg t]

theorem second (a b : Bool) : p.load a b (220+↑p.offset)=b := by
  have := p.pos
  rw [p.east _ _ _ (by omega),if_pos rfl]

theorem aSite (b : Bool) (i : Int) : p.load false b i≠p.load true b i ↔ i=220 :=
  direct.isolated (p.body b) i

theorem bSite (a : Bool) (i : Int) : p.load a false i≠p.load a true i ↔ i=220+↑p.offset := by
  have := p.pos
  by_cases l : 220<i
  · rw [p.east _ _ _ l,p.east _ _ _ l]
    split <;> simp_all
  have e : p.load a false i=p.load a true i := by
    by_cases g : i<220
    · exact direct.western a a (p.body false) (p.body true) 0 0 i g
    rw [show i=220 by omega,p.first,p.first]
  rw [e]
  simp;omega

variable {p} {n : Nat} {f : Bool → Bool → Nat → Bool}

theorem Check.trace (h : p.Check n f) (a b : Bool) (j : Nat) (l : j≤n) :
    seen (p.load a b) j=f a b j ∧ emit (p.load a b) j=f a b j := by
  have k := (direct.finite n a (p.body b) j l).symm.trans (h a b j l)
  exact ⟨k,(direct.signals a (p.body b) j).1.trans k⟩

theorem Check.needed (h : p.Check n f) (a : Bool) (j : Nat) (l : j≤n)
    (z : f a false j≠f a true j) (g : Row → Bool)
    (r : ∀x y : Row,(∀i : Int,i<220+↑p.offset → x i=y i) → g x=g y) :
    ∃b : Bool,g (p.load a b)≠seen (p.load a b) j := by
  have e : g (p.load a false)=g (p.load a true) := by
    apply r
    intro i u
    exact Decidable.byContradiction (fun v => (show i≠220+↑p.offset by omega) ((p.bSite a i).mp v))
  by_cases t : g (p.load a false)=seen (p.load a false) j
  · refine ⟨true,fun d=>z ?_⟩
    exact (h.trace a false j l).1.symm.trans (t.symm.trans (e.trans (d.trans (h.trace a true j l).1)))
  exact ⟨false,t⟩

theorem Check.path (h : p.Check n f) (a : Bool) (j : Nat) (l : j<n)
    (e : f a false j=f a true j) (r : f a false (j+1)≠f a true (j+1)) :
    Direct.Through (p.load a false) (p.load a true) (220+↑p.offset) j := by
  apply Direct.route j (p.bSite a)
  · intro i k
    by_cases t : i<220
    · exact direct.western a a (p.body false) (p.body true) j j i t
    rw [show i=220 by omega]
    exact (h.trace a false j (by omega)).1.trans (e.trans (h.trace a true j (by omega)).1.symm)
  rwa [(h.trace a false (j+1) l).1,(h.trace a true (j+1) l).1]

theorem Check.returns (h : p.Check n f) (a b : Bool) (d k : Nat)
    (l : d+k≤n+1) (e : ∀j,j<k → f a b (d+j)=f a b j) :
    Attached (p.load a b) d k := by
  intro j r
  exact (h.trace a b (d+j) (by omega)).1.trans (e j r |>.trans (h.trace a b j (by omega)).2.symm)

end Probe
end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
