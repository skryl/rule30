import Rule30.ForwardLoomBobbinSwitchDecode

/-! Renew the passive program and the single data slot until the
two timers produce the launch pulses. The operand always occupies
one five-bit record before one fixed control record. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Switch
open HiddenTile.Ivy.Fifo (Word line)
open Release (raw data rev slot change frame wing date)
set_option Elab.async false

def card (u : Tape) (p a : Bool) := u.map (rev p) ++ [data a,rev p 1]

def page (n m : Nat) (u : Tape) (a : Bool) :=
  frame n m (card u (change (n-m) false) a)

def width (u : Tape) := 5*(u.length+2)
def time (n m : Nat) (u : Tape) := date n (width u) m
def site (n m : Nat) (u : Tape) := time n m u+((wing n 1 m).length+5*u.length)+2

theorem restore (u : Tape) : u.map (rev false)=u := by rw [show rev false=id from rfl,List.map_id]

theorem refresh (u : Tape) (p : Bool) (h : Passive u) :
    children (u.map (rev p))=raw (u.map (rev (!p))) := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    have a : r.val<3 := h r (by simp)
    have b : birth (rev p r)=Circuit.draw (rev (!p) r) true := by
      have e : ∀q : Digit,∀v : Bool,q.val<3 → birth (rev v q)=Circuit.draw (rev (!v) q) true :=
        by decide +kernel
      exact e _ _ a
    rw [List.map_cons,List.map_cons,children,raw,List.flatMap_cons,List.flatMap_cons,b]
    exact congrArg (_ ++ ·) (ih (fun y f => h y (by simp [f])))

theorem renew (n : Nat) (u : Tape) (a : Bool) (h : Passive u) :
    Release.Fits n (width u) fun m => card u (change (n-m) false) (change m a) := by
  intro m l
  dsimp only
  constructor
  · rw [Release.size,card,List.length_append,List.length_map]
    rfl
  have e (p b : Bool) : children [data b,rev p 1]=raw [data (!b),rev (!p) 1] := by
    decide +revert +kernel
  rw [card,card,children,raw,List.flatMap_append,List.flatMap_append,
    ←children,←children,←raw,←raw,refresh _ _ h,e,
    show n-m=n-(m+1)+1 by omega,change,Bool.not_not]
  rfl

theorem layout (n m : Nat) (u : Tape) (a : Bool) :
    let p := change (n-m) false
    page n m u a=(wing n 1 m ++ raw (u.map (rev p))) ++
      (slot a ++ (raw [rev p 1] ++ wing n 4 m)) := by
  have x : Circuit.draw (data a) true=slot a := by cases a <;> rfl
  simp only [page,frame,card,raw,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc,x]

theorem readAt (n m : Nat) (u : Tape) (a : Bool) (p : Passive u) (h : m≤n) :
    let w := page n 0 u a
    phase (site n m u)=2 ∧ (line source w (site n m u)).head?=some (change m a) := by
  obtain ⟨_,q,e⟩ := Release.delivery (renew n u a p) m h
  change line source (page n 0 u a) (time n m u)=page n m u (change m a) at e
  rw [layout n m u (change m a)] at e
  have t := sweep e
  rw [List.length_append,Release.size,List.length_map,List.append_assoc] at t
  have f := scan.write (time n m u) (wing n 1 m)
  change phase (time n m u)=0 at q
  rw [q] at f
  have g : (time n m u+(wing n 1 m).length)%5=0 :=
    congrArg Fin.val (f.symm.trans (Release.schedule n 1 m h).1)
  constructor
  · apply Fin.ext
    change (time n m u+((wing n 1 m).length+5*u.length)+2)%5=2
    omega
  have l : 2<(slot (change m a)).length := by cases change m a <;> decide
  exact ((Gear.peek t 2 (by rw [List.length_append];omega)).trans
    (List.getElem?_append_left l)).trans (by cases change m a <;> rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Switch
