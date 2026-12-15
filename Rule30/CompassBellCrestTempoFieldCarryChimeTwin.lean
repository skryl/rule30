import Rule30.CompassBellCrestTempoFieldCarryChimeFamily

/-! Two concrete length-40 source inputs. Their physical rows
differ only at site zero. Both have unbounded source tapes, and
the very first cycle already returns the decisive selector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

def tape (s : Bool) : Word :=
  if s then z 6++[true]++z 10++[true]++z 16++[true]++z 5
  else z 1++[true]++z 16++[true]++z 21

def twin (s : Bool) := cfg 0 (tape s)
def origin (s : Bool) := 40+bias s
def row (s : Bool) := switched [false] s

theorem literal (s : Bool) : (tape s).length=40 ∧ (tape s)[6]?=some s := by
  cases s <;> decide

theorem primed (s : Bool) :
    Path (twin s) (origin s) (script s [false]) := by
  have h := pass 0 (tape s) [] (by cases s <;> decide)
  rw [List.append_nil,List.nil_append,(literal s).1,show batch 0 (tape s)=
    z (bias s)++(block s false++loop (!s)) by cases s <;> decide] at h
  have u := h.then (blanks _ _ _)
  cases s <;> exact u

theorem ready (s : Bool) :
    Path (twin s) (origin s+16) (test (!s) 0) := by
  have h := pass (Tag.phase s) (block s false) (loop (!s)) (by cases s <;> decide)
  rw [show batch (Tag.phase s) (block s false)=[] by cases s <;> decide,List.append_nil] at h
  apply (primed s).then
  cases s <;> simpa only [script,blocks,reg,List.append_nil,test,reps] using h

theorem phaseTape (p : Nat) (w : Word) (i : Nat) (h : i<w.length) :
    (go (cfg p w) i).phase.val=(p+i)%32 := by
  induction i generalizing p w with
  | zero => rfl
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons] at h
      rw [go,iterateSource,pop,←go,ih _ _ (by rw [List.length_append];omega)]
      omega

theorem localMark : ∀a,∀i : Fin 64,
    ((Tag.phase a+i.val)%32=25 ∧ (loop a)[i.val]?=some true) ↔ a=true ∧ i.val=1 := by
  decide +kernel

theorem inCycle (a : Bool) (n i : Nat) (l : i<64) :
    target.marked (go (test a n) i) ↔ a=true ∧ i=1 := by
  have h : i<(reps a (n+1)).length := by rw [repsLength];omega
  have p := phaseTape (Tag.phase a) _ _ h
  have q := fromTape (Tag.phase a) _ _ h
  rw [reps,List.getElem?_append_left (by change i<64;omega)] at q
  constructor
  · intro g
    exact (localMark a ⟨i,l⟩).mp ⟨p.symm.trans (congrArg Fin.val g.1),q.symm.trans g.2⟩
  intro g
  have u := (localMark a ⟨i,l⟩).mpr g
  exact ⟨Fin.ext (p.trans u.1),q.trans u.2⟩

theorem sourceTwin (s : Bool) (i : Nat) :
    target.marked (go (twin s) i) ↔ s=false ∧ ∃j,i=57+64*j := by
  have r := ready s
  by_cases l : i<origin s+16
  · exact iff_of_false (r.2 i l) (by rintro ⟨rfl,j,rfl⟩;unfold origin bias at l;simp at l;omega)
  let n := (i-(origin s+16))/64
  let j := (i-(origin s+16))%64
  have q : j<64 := by unfold j;omega
  have p : i=(origin s+16)+(64*n+j) := by unfold n j;omega
  conv => lhs; rw [p,plus,r.1,plus,count,inCycle _ _ _ q]
  cases s
  · rw [show origin false=40 by rfl] at p
    simp only [Bool.not_false, true_and]
    constructor
    · intro e;exact ⟨n,by omega⟩
    rintro ⟨m,h⟩;omega
  simp

theorem oneBit (s : Bool) : row s 0=s ∧ ∀i,i≠0 → row s i=row false i :=
  ⟨(activated (menu [false]) s).2,fun i h => sameSeed [false] s i h⟩

theorem reportsTwin (s : Bool) (t : Nat) :
    reports (row s) t ↔ s=false ∧ ∃n,t=189740+447663*n := by
  by_cases p : finish 1≤t
  · rw [row,branchReports [false] _ _ p p]
    cases s <;> simp [root,current,Recur.state,menu,head,Recur.result,finish,period]
  rw [row,asPair]
  unfold finish period at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
