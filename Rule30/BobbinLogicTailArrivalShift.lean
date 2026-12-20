import Rule30.BobbinLogicTailArrivalCycle

/-! A concrete freedom of the joint criterion. Any positive number of
normalized cells can cross the passive population. Each such change
breaks both individual normalized payload equations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
open Action (rep)
open Ages.Fold (Same)
set_option Elab.async false

def wide : Tape := [3,0,3,3,3,3]

theorem copies (n : Nat) : Same (rep wide n) (rep [2] n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep] <;> exact (show Same wide [2] from rfl).join ih

def left (k : Nat) (v : Program) : Program := ⟨v.middle++rep wide k,v.last⟩
def right (k : Nat) (v : Program) : Program := ⟨v.middle,rep [2] k++v.last⟩

theorem crossing (a b : Tape) (k n : Nat) :
    Same ((a++rep wide k)++rep [2] n++b) (a++rep [2] n++(rep [2] k++b)) := by
  have f := (((Same.refl a).join (copies k)).join (Same.refl (rep [2] n))).join (Same.refl b)
  have e : rep [2] k++rep [2] n=rep [2] n++rep [2] k := by
    rw [←rep.add,←rep.add,Nat.add_comm]
  rw [List.append_assoc a (rep [2] k),e] at f
  simpa only [List.append_assoc] using f

variable {d : Rotate.Code} {c v : Program} {b : Bool} {k : Nat}

theorem shift (h : Rotate.Works d c b (left k v)) : Fits d c b (right k v) := by
  have t (n : Nat) : compare d c b (right k v) n := by
    rw [compare,firstPayload,secondPayload,h.1.2,h.2.2,compares,←rep.mul]
    let a := Rotate.secondWord d b v
    let s := Rotate.firstWord d b v
    have f := crossing a s k (Trio.Branch.factor (d b).front*n)
    have e : Rotate.firstWord d b (right k v)=rep [2] k++s := by
      unfold s Rotate.firstWord right
      simp only
      rw [←List.append_assoc,←List.append_assoc,←rep.add,←rep.add,Nat.add_comm]
    rw [e]
    simpa only [a,s,Rotate.firstWord,Rotate.secondWord,left,right,List.append_assoc] using f
  exact ⟨h.1.1,h.2.1,t 0,t 1⟩

theorem changed (l : 0<k) (h : Rotate.Works d c b (left k v)) :
    ¬Same (firstPayload d c b) (Rotate.firstWord d b (right k v)) ∧
    ¬Same (secondPayload d c b) (Rotate.secondWord d b (right k v)) := by
  rw [firstPayload,secondPayload,h.1.2,h.2.2]
  have diff (a b : Tape) : ¬Same (a++rep [2] k++b) (a++b) := by
    intro e
    have g := congrArg (fun s : State => s.ones.length) e
    rw [List.append_assoc,send.append,send.append _ a b] at g
    have j : Branch.Quiet [2] := by unfold Branch.Quiet;decide
    rw [send.append,j.rep] at g
    have r := Branch.sec.rep j k (send 0 a).write
    unfold Branch.sec at r
    simp only [pre,List.length_append,r,Radix.repeatLength] at g
    have len : ∀p : Digit,(send p [2]).ones.length=1 := by decide
    rw [len] at g
    omega
  constructor
  · intro e
    exact diff _ _ (by simpa only [Rotate.firstWord,left,right,List.append_assoc] using e.flip)
  intro e
  have h' := (Same.refl (Rotate.secondWord d b v)).join (copies k)
  have v' := h'.flip.thenEq (by
    simpa only [Rotate.secondWord,left,right,List.append_assoc] using e :
      Same (Rotate.secondWord d b v++rep wide k) (Rotate.secondWord d b v))
  exact diff (Rotate.secondWord d b v) [] (by simpa only [List.append_nil] using v')

/-- Each arm of an ordinary installed operation provides an example
for every amount of displacement, without trusting an external replay. -/
theorem exampleAt (d : Rotate.Code) (v : Program) (b : Bool) (k : Nat) (l : 0<k) :
    let c := Rotate.install d (fun _ => left k v)
    Fits d c b (right k v) ∧ ¬Rotate.Works d c b (right k v) := by
  have h := Rotate.ready d (fun _ => left k v) b
  exact ⟨shift h,fun g => (changed l h).1 (by rw [firstPayload,g.1.2];rfl)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
