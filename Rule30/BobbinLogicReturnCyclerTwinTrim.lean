import Rule30.BobbinLogicReturnCyclerTwinCut

/-! A canonical form for a normalized front controller at the edge of
a variable population. Read backward from the cut and remove the longest
suffix that could have been supplied by that population. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
set_option Elab.async false

def previous (active : Bool) (q : Digit) := if active then q-2 else q

def reduce (active : Bool) (q : Digit) : Tape → State
  | [] => ⟨q,[]⟩
  | d::w =>
    let p := previous active q
    if d=p+1 then reduce active p w else ⟨q,d::w⟩

def core (active : Bool) (q : Digit) (w : Tape) := reduce active q w.reverse

theorem shorten (active : Bool) (p : Digit) (a : Tape) :
    core active (onward active p) (a++[p+1])=core active p a := by
  have h : previous active (onward active p)=p := by decide +revert
  simp only [core,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,reduce,h,if_true]

variable {active : Bool} {p q : Digit} {w a b : Tape}

theorem Gap.trim (g : Gap active p w q) (a : Tape) :
    core active q (a++w)=core active p a := by
  induction g generalizing a with
  | nil => rw [List.append_nil]
  | @cons p q w h ih =>
    rw [show a++(p+1)::w=(a++[p+1])++w by simp,ih,shorten]

theorem Aligned.same (g : Aligned active p a q b) :
    core active p a=core active q b := by
  rcases g with ⟨w,t,h⟩|⟨w,t,h⟩
  · rw [t,h.trim]
  · rw [t,h.trim]

theorem Gap.grow (h : Gap active p w q) :
    Gap active p (w++[q+1]) (onward active q) := by
  induction h with
  | nil => exact .cons (.nil _)
  | cons _ ih => exact .cons ih

theorem Aligned.push (g : Aligned active p a q b) :
    Aligned active p a (onward active q) (b++[q+1]) := by
  rcases g with ⟨w,t,h⟩|⟨w,t,h⟩
  · exact .inl ⟨_,by rw [t,List.append_assoc],h.grow⟩
  · cases h with
    | nil =>
      rw [List.append_nil] at t
      exact .inl ⟨_,by rw [t],.cons (.nil _)⟩
    | cons h =>
      exact .inr ⟨_,by rw [List.append_assoc];exact t,h⟩

theorem Aligned.grow {d : Digit} (g : Aligned active p a q b)
    (h : Gap active q w d) : Aligned active p a d (b++w) := by
  induction h generalizing b with
  | nil => rwa [List.append_nil]
  | @cons q d w _ ih =>
    rw [show b++(q+1)::w=(b++[q+1])++w by simp]
    exact ih g.push

theorem base (active : Bool) (p : Digit) (a : Tape) : Leads active p a p a :=
  ⟨[],(List.append_nil a).symm,.nil _⟩

theorem trace (active : Bool) (p : Digit) (a : Tape) :
    let c := reduce active p a
    Leads active c.write c.ones.reverse p a.reverse := by
  induction a generalizing p with
  | nil => exact base active p []
  | cons d a ih =>
    rw [reduce,List.reverse_cons]
    dsimp only
    split
    next h =>
      obtain ⟨w,t,g⟩ := ih (previous active p)
      refine ⟨_,by rw [t,List.append_assoc,h],?_⟩
      have i : onward active (previous active p)=p :=
        (show ∀ k x, onward k (previous k x)=x by decide) active p
      have j := g.grow
      rw [i] at j
      exact j
    next => simpa only [List.reverse_cons] using base active p (d::a).reverse

theorem origin (active : Bool) (p : Digit) (a : Tape) :
    let c := core active p a
    Leads active c.write c.ones.reverse p a := by
  have t := trace active p a.reverse
  rw [List.reverse_reverse] at t
  exact t

theorem canonical :
    Aligned active p a q b ↔ core active p a=core active q b := by
  refine ⟨Aligned.same,fun h => ?_⟩
  have g := origin active p a
  rw [h] at g
  have t : Aligned active p a (core active q b).write (core active q b).ones.reverse :=
    .inr g
  obtain ⟨w,e,j⟩ := origin active q b
  exact e.symm ▸ t.grow j

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
