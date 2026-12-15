import Rule30.WatchHeadCanalDuplexInlet

/-! Arbitrary lists of independent operand pairs. An edit of
either cell at the instant of its test replaces the complete
current board with the corresponding legal companion. -/
namespace Rule30.Cable.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
set_option maxRecDepth 4500

def change (p : Pair) (j : Bool) : Pair :=
  if j then (p.1,!p.2) else (!p.1,p.2)
def site (m : Int) (j : Bool) := m-7+j.toNat

theorem changed (m : Int) (p : Pair) (j : Bool) (i : Int) (l : m-18≤i) (r : i<m) :
    top m (change p j) i=if i=site m j then !top m p i else top m p i := by
  have q : ∀a b j : Bool,∀k : Fin 18,
      (plate (change (a,b) j)).testBit k.val=
       if k.val=11+j.toNat then !(plate (a,b)).testBit k.val
       else (plate (a,b)).testBit k.val := by decide +kernel
  simp only [top,show i=site m j ↔ (i-(m-18)).toNat=11+j.toNat by unfold site;omega]
  exact q p.1 p.2 j ⟨(i-(m-18)).toNat,by omega⟩

theorem flip (m : Int) (p : Pair) (ps : Program) (j : Bool) (y x : Row) :
    flipCell (board (p::ps) m y x) (site m j)=board (change p j::ps) m y x := by
  have h : m-18≤site m j ∧ site m j<m := by unfold site;cases j <;> simp <;> omega
  funext i
  simp only [flipCell,trial,board,panel,link,join]
  by_cases l : m-18≤i
  · by_cases r : i<m
    · simp only [if_pos r]
      simp only [if_neg (show ¬i<m-18 by omega),if_pos h.2,if_neg (show ¬site m j<m-18 by omega),changed m p j i l r]
      by_cases v : i=site m j <;> simp [v]
    rw [if_neg r,if_neg r,if_neg (show i≠site m j by omega)]
  simp only [if_neg (show i≠site m j by omega),if_pos (by omega : i<m),
    if_pos (by omega : i<m-18)]

theorem splice (ps qs : Program) (p : Pair) (j : Bool) (m : Int) (y x : Row)
    (h : Cap y (station m (ps++p::qs))) :
    flipCell (run (board (ps++p::qs) m y x) (ticks ps)) (site (station m ps) j)=
      run (board (ps++change p j::qs) m y x) (ticks ps) := by
  have g : Cap y (station m (ps++change p j::qs)) := by
    simpa only [station,List.length_append,List.length_cons] using h
  rw [advance _ _ _ _ _ h,advance _ _ _ _ _ g,flip]

def records (n : Nat) (a b : List Bool) : Program :=
  List.ofFn fun i : Fin n => (a[i.val]?.getD false,b[i.val]?.getD false)

theorem length (n : Nat) (a b : List Bool) : (records n a b).length=n := List.length_ofFn

theorem accept (n : Nat) (a b : List Bool) :
    valid (records n a b)=true ↔ ∀i<n,a[i]?.getD false=b[i]?.getD false := by
  rw [valid,List.all_eq_true]
  constructor
  · intro h i l
    have g := h _ (List.mem_ofFn.mpr ⟨⟨i,l⟩,rfl⟩)
    exact beq_iff_eq.mp g
  intro p x l
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp l
  exact beq_iff_eq.mpr (p i.val i.isLt)

theorem matched (n : Nat) (a : List Bool) : valid (records n a a)=true :=
  (accept n a a).mpr (fun _ _ => rfl)

theorem exact (n : Nat) (a b : List Bool) (e : a.length=b.length) (l : a.length≤n) :
    valid (records n a b)=true ↔ a=b := by
  constructor
  · intro q
    apply List.ext_getElem e
    intro i u v
    have g := (accept n a b).mp q i (by omega)
    simpa only [List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,Option.getD_some] using g
  rintro rfl
  exact matched _ _

end Rule30.Cable.Duplex
