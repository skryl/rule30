import Rule30.PentaTollSwiftBootSoloClock

/-! Two independent data fields and a fixed four-turn local
clock. The held bit at site 4 and the pulse at site −3 repeat the
two inputs in order. The finite table is a separate premise. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def marks (b : Bool) := List.ofFn (fun i : Fin 7 =>
  decide (i.val=2 ∨ i.val=6 ∨ (b=false ∧ (i.val=0 ∨ i.val=3))))
def launch (a b : Bool) := raw a (marks b)
def symbol (a b : Bool) (j : Nat) := if j%2=0 then a else b
def Table := ∀a b : Bool,
  let y := trial 3 a (marks b)
  seen y 1=b ∧ seen y 2=a ∧ seen y 3=(!b)
def stored (x : Row) : Nat → List Bool
  | 0 => [contact x 0,contact x 1]
  | j+1 => (stored x j).tail ++ [lamp x j]

theorem place (a b : Bool) (i : Int) (l : 220<i) :
    launch a b i=decide (i=223 ∨ i=227 ∨ (b=false ∧ (i=221 ∨ i=224))) := by
  rw [launch,raw,Profile.raw,standard.installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,if_neg (by omega),
    if_neg (by omega)]
  split
  · simp only [marks,List.getElem_ofFn]
    apply decide_eq_decide.mpr
    rw [show ((i-221).toNat=2) ↔ i=223 by omega,show ((i-221).toNat=6) ↔ i=227 by omega,
      show ((i-221).toNat=0) ↔ i=221 by omega,show ((i-221).toNat=3) ↔ i=224 by omega]
  rename_i h
  rw [marks,List.length_ofFn] at h
  cases b <;> simp <;> omega

theorem aSite (b : Bool) (i : Int) : launch false b i≠launch true b i ↔ i=220 :=
  standard.isolated (marks b) i

theorem bSites (a : Bool) (i : Int) : launch a false i≠launch a true i ↔ i=221 ∨ i=224 := by
  by_cases l : 220<i
  · rw [place _ _ _ l,place _ _ _ l]
    rw [ne_eq,decide_eq_decide]
    simp only [Bool.true_eq_false,false_and,true_and,or_false]
    omega
  have g : launch a false i=launch a true i := by
    by_cases u : i<220
    · exact standard.western a a (marks false) (marks true) 0 0 i u
    rw [show i=220 by omega]
    exact (standard.start a (marks false)).trans (standard.start a (marks true)).symm
  rw [g]
  simp;omega

theorem Table.read (h : Table) (a b : Bool) :
    seen (launch a b) 1=b ∧ seen (launch a b) 2=a ∧ seen (launch a b) 3=(!b) := by
  have v := h a b
  dsimp only at v
  rw [standard.finite 3 _ _ 1 (by decide),standard.finite 3 _ _ 2 (by decide),standard.finite 3 _ _ 3 (by decide)] at v
  exact v

theorem Table.pattern (h : Table) (a b : Bool) (j : Nat) (l : j<4) :
    seen (launch a b) j=if late j then !(symbol a b j) else symbol a b j := by
  obtain ⟨u,v,z⟩ := h.read a b
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · exact standard.start a (marks b)
  · exact u
  · exact v
  exact z

theorem Table.clock (h : Table) (a b : Bool) (j : Nat) (l : j<4) :
    contact (launch a b) j=symbol a b j ∧ lamp (launch a b) j=symbol a b j := by
  have v := actual a (marks b) j
  dsimp only at v
  rw [launch]
  rw [show seen (raw a (marks b)) j=_ from h.pattern a b j l] at v
  split at v
  · simp only [Bool.not_not] at v
    exact v
  exact v

theorem Table.rotate (h : Table) (a b : Bool) :
    let x := launch a b
    stored x 0=[a,b] ∧ stored x 1=[b,a] ∧ stored x 2=[a,b] ∧
      (∀j,j<2 → contact x (j+2)=lamp x j ∧ lamp x (j+2)=lamp x j) := by
  have p : contact (launch a b) 0=a := (h.clock a b 0 (by decide)).1
  have q : contact (launch a b) 1=b := (h.clock a b 1 (by decide)).1
  have r : lamp (launch a b) 0=a := (h.clock a b 0 (by decide)).2
  have s : lamp (launch a b) 1=b := (h.clock a b 1 (by decide)).2
  have t : stored (launch a b) 0=[a,b] := by rw [stored,p,q]
  have u : stored (launch a b) 1=[b,a] := by rw [stored,t,r];rfl
  refine ⟨t,u,?_,?_⟩
  · rw [stored,u,s];rfl
  intro j l
  rw [(h.clock a b (j+2) (by omega)).1,(h.clock a b (j+2) (by omega)).2,
    (h.clock a b j (by omega)).2,symbol,symbol,show (j+2)%2=j%2 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
