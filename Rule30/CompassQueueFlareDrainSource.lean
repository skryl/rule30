import Rule30.CompassQueueFlarePanelRange

/-!
Change the second appendant of the Relay program to zero. Before
the first phase-one visit with a high head the source trajectories
agree. At that visit the full generated residual has a simple form.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Pulse (Word)
open Bell.Crest.Scan.Relay (Before FirstMark sampleTape parts partsLength product blocks)
open Relay (atStep copies block)
set_option Elab.async false

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=2 then [false,true] else [decide (i.val=0)]

def input (m i : Nat) := sampleTape m (i+1)
def slot (m i : Nat) := m+2+i
def visit (m i : Nat) := 3*slot m i+1
def finish (m i : Nat) := visit m i+7*m+2
def state (w : Word) (j : Nat) := iterateSource CTS.next (CTS.initial program w) j

def copy (s : CTS.Config Relay.program) : CTS.Config program := ⟨s.phase,s.tape⟩
def cfg (p : Fin 3) (w : Word) : CTS.Config program := ⟨p,w⟩

theorem length (m i : Nat) : (input m i).length=3*m+4 := by
  rw [input,Bell.Crest.Scan.Relay.sameLength];omega

theorem add (s : CTS.Config program) (u v : Nat) :
    iterateSource CTS.next s (u+v)=iterateSource CTS.next (iterateSource CTS.next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem sameStep (s : CTS.Config Relay.program) (h : ¬Relay.target.marked s) :
    CTS.next (copy s)=copy (CTS.next s) := by
  rcases s with ⟨⟨i,l⟩,w⟩
  change i<3 at l
  cases w with
  | nil => rfl
  | cons b w =>
    cases b with
    | false => rfl
    | true =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · rfl
      · exact False.elim (h ⟨rfl,rfl⟩)
      rfl

variable {m i j : Nat} {w : Word}

theorem sameUntil (h : Before w j) : state w j=copy (atStep w j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state,add,atStep,Relay.plus]
    change CTS.next (state w j)=copy (CTS.next (atStep w j))
    rw [ih (fun a l => h a (by omega)),sameStep _ (h j (by omega))]

theorem quiet (m j : Nat) : ¬CTS.halted (state (input m (m+1)) j) := by
  have p : ∀ t, Relay.Active (atStep (input m (m+1)) t) :=
    (Bell.Crest.Scan.Relay.noChoice m).1
  rw [sameUntil (fun t _ => (p t).2)]
  exact (p j).1

theorem marked (h : i≤m) : FirstMark (input m i) (visit m i) := by
  rw [input,visit,show slot m i=m+1+(i+1) by unfold slot;omega]
  exact (Bell.Crest.Scan.Relay.firstChoice m (i+1) (by omega)).1

private theorem sweep (u w : Word) :
    atStep (blocks u++w) (3*u.length)=Relay.start (w++product u) := by
  induction u generalizing w with
  | nil => simp [blocks,product,atStep,iterateSource]
  | cons b u ih =>
    let v := if b then block true else [false,true]
    have e := (Relay.round b (blocks u++w)).1
    rw [show blocks (b::u)=block b++blocks u by rfl,List.append_assoc,List.length_cons,
      show 3*(u.length+1)=3+3*u.length by omega,atStep,Relay.plus,
      show iterateSource CTS.next _ 3=_ from e,List.append_assoc]
    exact (ih (w++v)).trans (by rw [List.append_assoc];rfl)

private theorem full (v : Word) (c : Bool) :
    atStep (Bell.Crest.Scan.Relay.tape false v c) (3*(v.length+1)+3)=
      Relay.start (product (v++[c])) := by
  have a := sweep (false::v) [c]
  rw [List.length_cons] at a
  have b : atStep ([c]++product (false::v)) 3=Relay.start (product (v++[c])) := by
    rw [product.eq_def (v++[c]),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (Relay.round c (product v)).1
  rw [Bell.Crest.Scan.Relay.tape,atStep,Relay.plus,show iterateSource CTS.next _ _=_ from a]
  exact b

private theorem payload (h : i≤m) :
    parts m (i+1)++[decide (m+1≠i+1)]=
      List.replicate i true++(false::List.replicate (m-i) true) := by
  apply List.ext_getElem
  · simp [partsLength];omega
  intro j a b
  simp only [List.length_append,List.length_singleton,partsLength] at a
  by_cases r : j<m
  · rw [List.getElem_append_left (by rw [partsLength];omega)]
    simp only [parts,List.getElem_ofFn]
    by_cases z : j<i
    · rw [List.getElem_append_left (by rw [List.length_replicate];omega),List.getElem_replicate]
      exact decide_eq_true (by omega)
    rw [List.getElem_append_right (by rw [List.length_replicate];omega)]
    by_cases e : j=i
    · subst j;simp
    simp [List.getElem_cons,show j-i≠0 by omega]
    omega
  rw [List.getElem_append_right (by rw [partsLength];omega),
      List.getElem_append_right (by rw [List.length_replicate];omega)]
  have e : j=m := by omega
  subst j
  by_cases u : i=m
  · subst m;simp [partsLength]
  simp [partsLength,List.getElem_cons,show m-i≠0 by omega]
  omega

private theorem allTrue (n : Nat) : product (List.replicate n true)=copies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change block true++product (List.replicate n true)=_
    rw [ih]
    rfl

private theorem join (m i : Nat) : copies m++copies i=copies (m+i) := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [copies,List.append_assoc,ih,Nat.succ_add];rfl

theorem packet (h : i≤m) :
    state (input m i) (visit m i)=cfg 1 (true::copies m) := by
  have a := full (parts m (i+1)) (decide (m+1≠i+1))
  rw [partsLength,payload h,product,List.flatMap_append] at a
  change _=Relay.start (product (List.replicate i true)++
      ([false,true]++product (List.replicate (m-i) true))) at a
  rw [allTrue,allTrue] at a
  have b := (Relay.rotate i ([false,true]++copies (m-i))).1
  rw [List.append_assoc,join,Nat.sub_add_cancel h] at b
  rw [sameUntil (fun j l => ((marked h).1 j l).2),input,sampleTape,
      decide_eq_false (show i+1≠0 by omega),visit,
      show 3*slot m i+1=3*(m+1)+3+(3*i+1) by unfold slot;omega,
      atStep,Relay.plus,show iterateSource CTS.next _ _=_ from a,Relay.plus,
      show iterateSource CTS.next _ _=_ from b]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
