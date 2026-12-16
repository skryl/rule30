import Rule30.DoubleRelayBobbinWeaveTap

/-! Every emitted digit has a literal writer and another raw read
on the next pass. The older output remains in front of that digit.
Both sets of moving samples are taken on the same initial orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.QueueRun
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false

theorem written_digit (m : Machine) (q : Bool) (t : Script) (x y : Word) (b : Bool)
    (e : (scan m.compile q t).2=x++b::y) :
    ∃r s : Script,t=r++some b::s ∧ scan m.compile q r=(false,x) := by
  induction t generalizing q x with
  | nil => simp [scan] at e
  | cons a t ih =>
    cases a with
    | none =>
      obtain ⟨r,s,h,z⟩ := ih (!q) x e
      exact ⟨none::r,s,by rw [h];rfl,z⟩
    | some a =>
      cases q with
      | true =>
        obtain ⟨r,s,h,z⟩ := ih true x e
        exact ⟨some a::r,s,by rw [h];rfl,by rw [scan,z];rfl⟩
      | false =>
        change a::(scan m.compile false t).2=_ at e
        cases x with
        | nil =>
          have c : a=b := (List.cons.inj e).1
          exact ⟨[],t,by rw [c];rfl,rfl⟩
        | cons d x =>
          obtain ⟨rfl,v⟩ := List.cons.inj e
          obtain ⟨r,s,h,z⟩ := ih false x v
          exact ⟨some a::r,s,by rw [h];rfl,by rw [scan,z];rfl⟩

def script (m : Machine) (w : Word) (k : Nat) :=
  stream m.compile (m.state (false,w) k)
def pivotTime (m : Machine) (w : Word) (k : Nat) :=
  time m w k+8*(m.state (false,w) k).2.length

theorem pivotVisit (m : Machine) (w : Word) (k : Nat) :
    config (source m) (input w) (pivotTime m w k)=
      pivot m.compile (m.state (false,w) k).1 (script m w k) := by
  rw [config,pivotTime,Code.plus,←config,reached,middleAt]
  rfl

theorem finish (m : Machine) (w : Word) (k : Nat) :
    time m w (k+1)=pivotTime m w k+(middle (script m w k)).length := by
  rw [time,clock,m.simulated,cost,←Nat.add_assoc]
  rfl

def writer (m : Machine) (w : Word) (k : Nat) (r : Script) :=
  pivotTime m w k+((middle r).length+2)

theorem produced (m : Machine) (w : Word) (k : Nat) (b : Bool) (r s : Script) (x : Word)
    (d : script m w k=r++some b::s)
    (e : scan m.compile (m.state (false,w) k).1 r=(false,x)) :
    let t := writer m w k r
    t+1<time m w (k+1) ∧
    Reads m w t (!b) (letter false) ∧ Reads m w (t+1) b (letter true) ∧
    line (source m) (input w) (t+2)=
      (List.replicate 4 false++middle s)++(input x++letter b) := by
  let p := (m.state (false,w) k).1
  let a := middle r++[false,false]
  let z := List.replicate 4 false++middle s
  have v : config (source m) (input w) (pivotTime m w k)=⟨slot p,a++(!b)::b::z⟩ := by
    rw [pivotVisit,d,pivot]
    simp only [a,z,middle,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    cases b <;> rfl
  have l : a.length=(middle r).length+2 := by simp [a]
  have q := scanned m.compile p r
  rw [e] at q
  have u := at_two v
  rw [l,←Code.add,←Code.add,←Code.add,q.1] at u
  have f : (source m).rules (Code.shift (p:=source m) (slot false) 2)=letter false ∧
      (source m).rules (Code.shift (Code.shift (p:=source m) (slot false) 2) 1)=letter true :=
    ⟨rfl,rfl⟩
  rw [f.1,f.2] at u
  dsimp only
  refine ⟨?_,u.1,u.2,?_⟩
  · simp only [writer,finish,d,middle,List.flatMap_append,List.flatMap_cons,
      List.length_append,show (record (some b)).length=8 by cases b <;> rfl]
    omega
  have c : a++(!b)::b::z=(middle r++[false,false,!b,b])++z := by
    simp [a,List.append_assoc]
  rw [c] at v
  have t : writer m w k r+2=pivotTime m w k+(middle r++[false,false,!b,b]).length := by
    rw [writer,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega
  change (iterateSource CTS.next (CTS.initial (source m) (input w)) _).tape=_
  rw [t,Code.plus,←config,v,Code.passBy]
  have out : Code.emit (p:=source m) (slot false) [false,false,!b,b]=letter b := by
    cases b <;> rfl
  simp only [Eight.emit.append,q.1,q.2,out,z]

/-- For an arbitrary split x b y of any produced word, the two
source commands writing b and the two later commands interpreting
b all have raw witnesses. The older part x lies directly in front
of b after the write. -/
theorem feeds {m : Machine} {w x y : Word} {k : Nat} {b : Bool}
    (e : (m.state (false,w) (k+1)).2=x++b::y) :
    ∃r s : Script,
      let t := writer m w k r
      script m w k=r++some b::s ∧
      t+1<time m w (k+1)+8*x.length ∧
      Reads m w t (!b) (letter false) ∧ Reads m w (t+1) b (letter true) ∧
      line (source m) (input w) (t+2)=
        (List.replicate 4 false++middle s)++(input x++letter b) ∧
      AtLetter m w (k+1) x.length b := by
  have a := input_visit e
  have z := e
  rw [Machine.state,←m.exactly] at z
  obtain ⟨r,s,h,g⟩ := written_digit m (m.state (false,w) k).1 (script m w k) x y b z
  obtain ⟨d,p,q,l⟩ := produced m w k b r s x h g
  exact ⟨r,s,h,Nat.lt_of_lt_of_le d (Nat.le_add_right _ _),p,q,l,a⟩

end Rule30.DoubleRelay.Bobbin.Weave.QueueRun
