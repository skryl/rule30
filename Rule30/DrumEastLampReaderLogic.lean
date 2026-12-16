import Rule30.DrumEastLampReaderFinite
import Rule30.DrumEastLampStreamLogic

/-! The same observer reads every three-input truth table. Three quiet
commands prepare a pair, a calibrated front input computes F(A,B,D),
and a calibrated rear input displays it while consuming control V.
The observer has no access to F, D, V or the slot number. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open Roll (plain)
open Logic (Table eval delta)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def instruction (fs : Nat → Table) (d v : Nat → Bool) (i : Nat) (qs : List Nat) : Action :=
  if i%5=3 then scheduled .front qs (d (i/5))
  else if i%5=4 then scheduled .rear qs (v (i/5))
  else .gate (Logic.op (fs (i/5)) (i%5))

def load (fs : Nat → Table) (d v : Nat → Bool) : Nat → List Nat
  | 0 => plain 225
  | j+1 =>
    let qs := load fs d v j
    qs++slot (instruction fs d v j qs,0)

def machine (fs : Nat → Table) (d v : Nat → Bool) : Program :=
  fun i => (instruction fs d v i (load fs d v i),0)

/-- Specification of the two live bits after each complete group. -/
def runTables (fs : Nat → Table) (d v : Nat → Bool) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | j+1 =>
    let q := runTables fs d v a b j
    let z := eval (fs j) q.1 q.2 (d j)
    (z,xor (v j) (delta (fs j) q.1 q.2 && z))

def value (fs : Nat → Table) (d v : Nat → Bool) (a b : Bool) (j : Nat) :=
  let q := runTables fs d v a b j
  eval (fs j) q.1 q.2 (d j)

variable (fs : Nat → Table) (d v : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem loaded : prior (machine fs d v) j=load fs d v j := by
  induction j with
  | zero => simp [prior,load,tape]
  | succ j ih => rw [priorNext,ih,load];rfl

theorem quietStage (k : Nat) (l : k<3) :
    (machine fs d v (5*j+k)).1=.gate (Logic.op (fs j) k) := by
  dsimp only [machine]
  rw [instruction,if_neg (by omega),if_neg (by omega),show (5*j+k)/5=j by omega,
    show (5*j+k)%5=k by omega]

theorem inputStage :
    let p := machine fs d v
    (p (5*j+3)).1=scheduled .front (prior p (5*j+3)) (d j) := by
  dsimp only
  rw [loaded]
  dsimp only [machine]
  rw [instruction,if_pos (by omega),show (5*j+3)/5=j by omega]

theorem controlStage :
    let p := machine fs d v
    (p (5*j+4)).1=scheduled .rear (prior p (5*j+4)) (v j) := by
  dsimp only
  rw [loaded]
  dsimp only [machine]
  rw [instruction,if_neg (by omega),if_pos (by omega),show (5*j+4)/5=j by omega]

theorem onlyControl (i : Nat) {c f : Bool}
    (e : (machine fs d v i).1=feed .rear c f) : i%5=4 ∧ xor c f=v (i/5) := by
  dsimp only [machine] at e
  rw [instruction] at e
  split at e
  · contradiction
  split at e
  · rename_i h
    rw [scheduled,feedEqual] at e
    rw [← e.2.1,← e.2.2]
    exact ⟨h,(show ∀x y : Bool,xor (xor x y) y=x by decide) _ _⟩
  contradiction

private theorem fromStock {p : Program} (h : Regular p) {i : Nat} {m : Mode} {s : Bool}
    (e : (p i).1=scheduled m (prior p i) s) (a b : Bool) (tail : Row) :
    row p a b tail (-10546-12540*(i:Int))=s := by
  rw [scheduled] at e
  have l := encoded p a b tail i e
  rw [show ∀x y : Bool,xor (xor x y) y=x by decide,point,pace _ _ h] at l
  exact Eq.trans (congrArg _ (by omega)) l

theorem tableLiterals :
    let x := row (machine fs d v) a b tail
    x (-48166-62700*(j:Int))=d j ∧ x (-60706-62700*(j:Int))=v j := by
  have l := fromStock (fun _ => rfl) (inputStage fs d v j) a b tail
  have r := fromStock (fun _ => rfl) (controlStage fs d v j) a b tail
  exact ⟨Eq.trans (congrArg _ (by omega)) l,Eq.trans (congrArg _ (by omega)) r⟩

theorem tableWrite :
    let p := machine fs d v
    let q := state p a b (5*j)
    state p a b (5*j+4)=(delta (fs j) q.1 q.2,eval (fs j) q.1 q.2 (d j)) := by
  have e := Logic.triple (p:=machine fs d v) (j:=5*j) (f:=fs j) a b
    (quietStage fs d v j 0 (by decide)) (quietStage fs d v j 1 (by decide))
    (quietStage fs d v j 2 (by decide))
  dsimp only
  rw [state,inputStage,scheduled,feed,effect,
    show ∀x y : Bool,xor (xor x y) y=x by decide,e,Logic.certified,Logic.pair]
  dsimp only
  rw [Logic.combine]

theorem tableState : state (machine fs d v) a b (5*j)=runTables fs d v a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 5*(j+1)=5*j+4+1 by omega,state,controlStage,scheduled,feed,effect,
      show ∀x y : Bool,xor (xor x y) y=x by decide,tableWrite,ih,runTables]

theorem tableAnswer :
    (state (machine fs d v) a b (5*j+4)).2=value fs d v a b j := by
  rw [tableWrite,tableState]
  rfl

/-- Two literal sites at different times see the same generated
function value. The later one shares a row with the control marker. -/
theorem tableSites :
    let x := row (machine fs d v) a b tail
    view x (36192+42900*j) 517=value fs d v a b j ∧
      view x (41567+42900*j) 76=value fs d v a b j := by
  let p := machine fs d v
  have h := controlStage fs d v j
  dsimp only at h
  rw [scheduled] at h
  have s := (picture p a b tail (5*j+4) h).2.2.2.1
  rw [dates _ _ (fun _ => rfl),show 7247+8580*(5*j+4)=41567+42900*j by omega] at s
  have y := single p a b tail (5*j+3) (fun _ => rfl)
  rw [show 10452+8580*(5*j+3)=36192+42900*j by omega] at y
  exact ⟨y.trans (tableAnswer fs d v a b j),s.trans (tableAnswer fs d v a b j)⟩

/-- One and the same spatial predicate works for all 256 tables, in
any order and for all inputs, at every tick of the unedited orbit. -/
theorem tableReports (t : Nat) (u w : Bool) :
    report (view (row (machine fs d v) a b tail) t) .rear u w=true ↔
      ∃j,t=41567+42900*j ∧ value fs d v a b j=u ∧ v j=w := by
  rw [reports]
  constructor
  · rintro ⟨i,l,q,c,f,e,g⟩
    obtain ⟨z,k⟩ := onlyControl fs d v i e
    rw [dates _ _ (fun _ => rfl)] at l
    have r := tableAnswer fs d v a b (i/5)
    rw [show 5*(i/5)+4=i by omega] at r
    exact ⟨i/5,by omega,r.symm.trans q,k.symm.trans g⟩
  rintro ⟨i,l,q,g⟩
  have h := controlStage fs d v i
  dsimp only at h
  rw [scheduled] at h
  exact ⟨5*i+4,by rw [dates _ _ (fun _ => rfl)];omega,(tableAnswer fs d v a b i).trans q,
    _,_,h,by rw [show ∀x y : Bool,xor (xor x y) y=x by decide,g]⟩

theorem tableHits (t : Nat) :
    readBit (view (row (machine fs d v) a b tail) t) .rear 76=true ↔
      ∃j,t=41567+42900*j ∧ value fs d v a b j=true := by
  rw [raw]
  constructor
  · rintro ⟨i,l,⟨c,f,e⟩,q⟩
    have z := (onlyControl fs d v i e).1
    rw [dates _ _ (fun _ => rfl)] at l
    have r := tableAnswer fs d v a b (i/5)
    rw [show 5*(i/5)+4=i by omega] at r
    exact ⟨i/5,by omega,r.symm.trans q⟩
  rintro ⟨i,l,q⟩
  have h := controlStage fs d v i
  dsimp only at h
  rw [scheduled] at h
  exact ⟨5*i+4,by rw [dates _ _ (fun _ => rfl)];omega,⟨_,_,h⟩,
    (tableAnswer fs d v a b i).trans q⟩

/-- A finite list of tables followed by a silent, repeating continuation. -/
theorem tableFinite (n t : Nat) (u w : Bool) :
    let p := stop (machine fs d v) (5*n)
    report (view (row p a b tail) t) .rear u w=true ↔
      ∃j,j<n ∧ t=41567+42900*j ∧ value fs d v a b j=u ∧ v j=w := by
  dsimp only
  rw [truncated (fun _ => rfl),tableReports]
  constructor
  · rintro ⟨q,i,e,y,z⟩
    exact ⟨i,by omega,e,y,z⟩
  rintro ⟨i,l,e,y,z⟩
  exact ⟨by omega,i,e,y,z⟩

end Rule30.DrumEast.Lamp.Stream.Reader
