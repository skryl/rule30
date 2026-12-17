import Rule30.PentaTollSwiftWakeBellPower

/-!
A left-moving discrepancy on the eight-cell periodic background.
The preceding ray stays zero. The discrepancy therefore persists
through every update regardless of the entire eastern region. It
both starts a clock with unbounded exact periods and forces the
stationary comparison to report repeatedly.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray Agree advance)
open ZeroReturn
open ZeroReturn.GrowingGate (ether spatial etherReturns)
set_option Elab.async false
set_option maxHeartbeats 2100000

def Launch (x : Row) (j s : Nat) :=
  Agree 0 x ether ∧ j%8=0 ∧ s%5=0 ∧
    Agree (↑j-1) (ray x s) ether ∧ ray x s j=false

def Schedule (x : Row) (d j : Nat) :=
  (∀ t,t<d+j → ¬alarm (run x t) (-↑d)) ∧
  alarm (run x (d+j)) (-↑d) ∧
  ∀ t,d+j≤t → ∃ u,t≤u ∧ u+(d+j)≤2*t ∧ alarm (run x u) (-↑d)

variable {x : Row} {j s t d : Nat}

theorem origin (x : Row) : ray x 0=x := by funext i;simp [ray,run]

theorem phase (t : Nat) : ray ether t=ray ether (t%5) := by
  have step (q r : Nat) : ray ether (r+5*q)=ray ether r := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,←Nat.add_assoc,etherReturns,ih]
  exact (congrArg (ray ether) (Nat.mod_add_div t 5).symm).trans (step _ _)

theorem rest (e : t%5=0) : ray ether t=ether := by rw [phase,e,origin]

theorem lanes (g : j%8=0) (t : Nat) :
    ray ether t (↑j-1)=false ∧ (!ray ether t j)=(lane 5 24).bit t := by
  have table : ∀ i : Fin 5,
      ray ether i.val 7=false ∧ (!ray ether i.val 0)=(24:Nat).testBit i.val := by
    decide +kernel
  rw [phase,spatial _ (j:=7) (i:=↑j-1) (by omega),
    spatial _ (j:=0) (i:=↑j) (by omega)]
  exact table ⟨t%5,by omega⟩

theorem Launch.agree (a : Launch x j s) (l : s≤t) :
    Agree (↑j-1) (ray x t) (ray ether t) := by
  have q := a.2.2.2.1.after (t-s)
  rw [←Carrier.add,Nat.add_sub_of_le l] at q
  have rhs : ray ether (t-s)=ray ether t := by
    conv => rhs;rw [←Nat.add_sub_of_le l,Carrier.add,rest a.2.2.1]
  rwa [rhs] at q

theorem Launch.stored (a : Launch x j s) (l : s≤t) :
    ray x t j=(!ray ether t j) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  induction u with
  | zero =>
    rw [Nat.add_zero,a.2.2.2.2,rest a.2.2.1,ether,show (↑j:Int)%8=0 by have := a.2.1;omega]
    rfl
  | succ u ih =>
    have f := a.agree (show s≤s+u by omega)
    rw [←Nat.add_assoc,advance,advance,f (↑j-2) (by omega),f (↑j-1) (by omega),
      (lanes a.2.1 _).1,ih (by omega)]
    simp [localRule]

theorem Launch.ready (a : Launch x j s) : (clock j s).Ready x := by
  constructor
  · intro t l
    exact (a.agree l (↑j-1) (by omega)).trans (lanes a.2.1 _).1
  intro t l
  exact (a.stored l).trans (lanes a.2.1 _).2

theorem Launch.different (a : Launch x j s) (l : s≤t) (k : Nat) (p : 0<k) :
    ray x t j≠ray x t (↑j-↑(k*8:Nat)) := by
  rw [a.stored l,a.agree l _ (by omega),spatial t (i:=↑j-↑(k*8:Nat)) (j:=↑j) (by omega)]
  simp

theorem Launch.defect (a : Launch x j s) : Defect x j 8 :=
  fun k p t => ⟨s+t,by omega,a.different (by omega) k p⟩

theorem Launch.growth (a : Launch x j s) : Dynamic x (clock j s) :=
  dynamic (five a.ready) a.defect

theorem calm {i b : Int} (f : Agree b (ray x t) (ray ether t)) (l : i+↑t≤b) :
    ¬alarm (run x t) i := by
  have eq (r : Int) (g : r≤i) : run x t r=run x t (r-8) := by
    have v : ray x t (r+↑t)=ray x t (r-8+↑t) := by
      rw [f _ (by omega),f _ (by omega)]
      exact spatial _ (by omega)
    rwa [ray,ray,Int.add_sub_cancel,Int.add_sub_cancel] at v
  exact fun bad => bad.elim (fun h => h (eq _ (by omega))) (fun h => h (eq _ (by omega)))

theorem Launch.schedule (a : Launch x j s) (l : s≤d) : Schedule x d j := by
  have repeated (t : Nat) (b : d+j≤t) :
      ∃ u,t≤u ∧ u+(d+j)≤2*t ∧ alarm (run x u) (-↑d) := by
    have f := a.different (t:=t) (by omega) 1 (by decide)
    rw [Nat.one_mul,show (↑(8:Nat):Int)=8 by decide] at f
    obtain ⟨u,g,h,r⟩ := forced (i:= -↑d) f (by omega)
    exact ⟨u,g,by omega,r⟩
  obtain ⟨u,g,h,r⟩ := repeated (d+j) (by omega)
  refine ⟨fun t b => ?_,by rwa [show d+j=u by omega],repeated⟩
  by_cases v : s≤t
  · exact calm (a.agree v) (by omega)
  exact calm (a.1.after t) (by omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
