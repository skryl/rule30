import Rule30.CompassBellApertureTrain
import Rule30.Plan.Pass

/-!
A restricted cyclic tag source whose first mark is always generated.
Input groups are 1 b 0 0 0. Slot zero appends a neutral group 10000.
Slot one on a one appends 00001, which will be marked in slot four.
Every initial group is read without a mark. Nonempty all-neutral
inputs circulate forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated

open List (replicate)

def group (b : Bool) : Symbols := [true,b,false,false,false]
def endBit : Symbols := [false,false,false,false,true]

def program : CTS.Program where
  size := 5
  positive := by decide
  rules i := if i.val=0 then group false else if i.val=1 then endBit else []

def target : Rule30.Plan.Target where
  prog := program
  mark := ⟨4,by decide⟩
  width := 5
  expands := by decide
  fits := by decide +kernel

abbrev State := CTS.Config program
def start (w : Symbols) : State := CTS.initial program w
def payload (w : Symbols) := w.flatMap group
def write (b : Bool) := group false ++ if b then endBit else []
def written (w : Symbols) := w.flatMap write
def source (w : Symbols) := start (payload w)

abbrev atStep (c : State) := iterateSource CTS.next c
abbrev Mark (c : State) := target.marked c
def FirstMark (c : State) (k : Nat) := Mark (atStep c k) ∧ ∀ j<k, ¬Mark (atStep c j)

inductive Clear : State → Nat → State → Prop
  | done (c : State) : Clear c 0 c
  | step {c d : State} {n : Nat} : ¬Mark c → Clear (CTS.next c) n d → Clear c (n+1) d

variable {c d e : State} {m n : Nat}

theorem Clear.add (r : Clear c m d) (s : Clear d n e) : Clear c (m+n) e := by
  induction r with
  | done => rwa [Nat.zero_add]
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih s)

theorem Clear.arrive (r : Clear c m d) (n : Nat) : atStep c (m+n)=atStep d n := by
  induction r with
  | done => rw [Nat.zero_add]
  | step _ _ ih => rw [Nat.succ_add]; exact ih

theorem Clear.quiet (r : Clear c m d) {k : Nat} (b : k<m) : ¬Mark (atStep c k) := by
  induction r generalizing k with
  | done => omega
  | step h _ ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih (by omega : k<_)

theorem Clear.transfer (r : Clear c m d) (s : FirstMark d n) : FirstMark c (m+n) := by
  refine ⟨by rw [r.arrive];exact s.1,?_⟩
  intro j h
  by_cases b : j<m
  · exact r.quiet b
  rw [show j=m+(j-m) by omega,r.arrive]
  exact s.2 _ (by omega)

theorem Clear.cycle (r : Clear c m c) (b : 0<m) : ¬Halts CTS.next Mark c := by
  rintro ⟨k,g⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : k<m
    · exact r.quiet q g
    change Mark (atStep c k) at g
    rw [show k=m+(k-m) by omega,r.arrive] at g
    exact ih _ (by omega) g

theorem consume (b : Bool) (v : Symbols) :
    Clear (start (group b++v)) 5 (start (v++write b)) := by
  cases b <;>
    refine .step ?_ (.step ?_ (.step ?_ (.step ?_ (.step ?_ ?_))))
  all_goals simp [Mark,Rule30.Plan.Target.marked,target,CTS.next,group,write,start,CTS.initial,program]
  all_goals exact .done _

theorem scan (u v : Symbols) :
    Clear (start (payload u++v)) (5*u.length) (start (v++written u)) := by
  induction u generalizing v with
  | nil =>
    simp only [payload,written,List.flatMap_nil,List.nil_append,List.append_nil,
      List.length_nil,Nat.mul_zero]
    exact .done _
  | cons b u ih =>
    rw [payload,List.flatMap_cons,List.append_assoc,List.length_cons,Nat.mul_succ,
      Nat.add_comm,written,List.flatMap_cons]
    have s := (consume b (payload u++v)).add (by
      rw [List.append_assoc]
      exact ih (v++write b))
    rw [List.append_assoc] at s
    exact s

theorem whole (u : Symbols) : Clear (source u) (5*u.length) (start (written u)) := by
  simpa only [source,List.append_nil,List.nil_append] using scan u []

theorem initial_clear (u : Symbols) (i : Nat) (a : i<(payload u).length) :
    ¬Mark (atStep (source u) i) := by
  have h : (payload u).length=5*u.length := by
    clear a
    induction u with
    | nil => rfl
    | cons b u ih =>
      change (u.flatMap group).length=5*u.length at ih
      rw [payload,List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,
          Nat.add_comm]
      rfl
  exact (whole u).quiet (by omega)

theorem neutral (i : Nat) : written (replicate i false)=payload (replicate i false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change written _=payload _ at ih
    simp only [List.replicate_succ,written,payload,List.flatMap_cons]
    rw [show (replicate i false).flatMap write=(replicate i false).flatMap group from ih]
    rfl

theorem last (v : Symbols) : FirstMark (start (endBit++v)) 4 := by
  constructor
  · exact ⟨rfl,rfl⟩
  intro j h
  rcases (by omega : j=0 ∨ j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl|rfl <;>
    simp [Mark,Rule30.Plan.Target.marked,target,atStep,iterateSource,CTS.next,start,endBit,CTS.initial,program]

theorem generated (i : Nat) (u : Symbols) :
    FirstMark (source (replicate i false++true::u)) (5*(replicate i false++true::u).length+5*i+9) := by
  rw [Nat.add_assoc]
  apply (whole _).transfer
  have h : written (replicate i false++true::u)=
      payload (replicate (i+1) false)++(endBit++written u) := by
    rw [written,List.flatMap_append,
      show (replicate i false).flatMap write=payload (replicate i false) from neutral i,
      payload,List.replicate_succ',payload,List.flatMap_append]
    simp [write,written,List.append_assoc]
  rw [h]
  have r := scan (replicate (i+1) false) (endBit++written u)
  rw [List.length_replicate] at r
  rw [show 5*i+9=5*(i+1)+4 by omega]
  apply r.transfer
  rw [List.append_assoc]
  exact last _

theorem loop (i : Nat) :
    Clear (source (replicate i false)) (5*i) (source (replicate i false)) := by
  have s := whole (replicate i false)
  rw [neutral,List.length_replicate] at s
  exact s

theorem circulating (i t : Nat) : ¬CTS.halted (atStep (source (replicate (i+1) false)) t) := by
  let s := source (replicate (i+1) false)
  have nonempty : ¬CTS.halted s := by
    simp [s,source,payload,List.replicate_succ,start,CTS.initial,group,CTS.halted]
  have repeatCycle (k : Nat) : Clear s (5*(i+1)*k) s := by
    induction k with
    | zero => rw [Nat.mul_zero];exact .done _
    | succ k ih => rw [Nat.mul_succ];exact ih.add (loop _)
  change ¬CTS.halted (atStep s t)
  intro h
  have stays (n : Nat) : CTS.halted (atStep s (t+n)) := by
    have move (d : State) (k : Nat) : atStep d (k+1)=CTS.next (atStep d k) := by
      induction k generalizing d with
      | zero => rfl
      | succ k ih => exact ih (CTS.next d)
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [←Nat.add_assoc,move]
      simp [CTS.halted,CTS.next,show (atStep s (t+n)).tape=[] from ih]
  have l : t≤5*(i+1)*t := by
    simpa using Nat.mul_le_mul_right t (show 1≤5*(i+1) by omega)
  have e := stays (5*(i+1)*t-t)
  rw [Nat.add_sub_cancel' l,show 5*(i+1)*t=5*(i+1)*t+0 from rfl,(repeatCycle t).arrive] at e
  exact nonempty e

theorem unmarked (i : Nat) : ¬Halts CTS.next Mark (source (replicate i false)) := by
  cases i with
  | zero =>
    have h : Clear (source []) 1 (source []) := .step (fun g => nomatch g.2) (.done _)
    exact h.cycle (by decide)
  | succ i => exact (loop (i+1)).cycle (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated
