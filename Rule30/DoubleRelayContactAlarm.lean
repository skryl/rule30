import Rule30.DoubleRelayContactGate

/-!
The countdown and the adder meet at a fixed station. The resulting
six-cell word cannot occur there at any earlier tick.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler Packet

def alarm : Detector := ⟨17,[true,true,false,false,false,true],by decide⟩

structure Gap (x : Row) (b : Int) : Prop where
  one : x b=true
  blank : ∀ j, 20≤j → j<b → x j=false

variable {x : Row} {r m y : Nat} {b : Int}

theorem Ready.front (h : Ready x r m y) : Gap x (aim r) := ⟨h.mark,h.gap⟩

theorem Gap.step (h : Gap x b) (ok : 22≤b) : Gap (frame x 1) (b-2) := by
  have e (j : Int) : frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
    change localRule (x (j+1-1)) (x (j+1)) (x (j+1+1))=_
    rw [Int.add_sub_cancel,show j+1+1=j+2 by omega]
  constructor
  · rw [e,h.blank _ (by omega) (by omega),h.blank _ (by omega) (by omega),
      Int.sub_add_cancel,h.one]
    rfl
  intro j a z
  rw [e,h.blank _ a (by omega),h.blank _ (by omega) (by omega),h.blank _ (by omega) (by omega)]
  rfl

theorem Gap.many (h : Gap x b) (t : Nat) (ok : 20+2*(t:Int)≤b) :
    Gap (frame x t) (b-2*(t:Int)) := by
  induction t with
  | zero => simpa [Ruler.origin] using h
  | succ t ih =>
    rw [Ruler.add,show b-2*↑(t+1:Nat)=b-2*(t:Int)-2 by omega]
    exact (ih (by omega)).step (by omega)

theorem posted (x : Row) (r i : Nat) (le : i≤r) :
    run (place x r) (512*i)=place (frame x (512*i)) (r-i) := by
  funext j
  rw [beforePlace,place]
  congr 1
  omega

theorem Ready.silent (h : Ready x r m y) (t : Nat) (lt : t<512*r) :
    ¬ alarm.fires (run (place x r) t) := by
  have g := h.front.many t (by unfold aim;omega)
  intro v
  rcases (show t+3≤512*r ∨ t+2=512*r ∨ t+1=512*r by omega) with e | e | e
  · have a : run (place x r) t 17=true := v ⟨0,by decide⟩
    rw [beforePlace,g.blank _ (by omega) (by unfold aim;omega)] at a
    contradiction
  · have a : run (place x r) t 18=true := v ⟨1,by decide⟩
    rw [beforePlace,g.blank _ (by omega) (by unfold aim;omega)] at a
    contradiction
  have a : run (place x r) t 21=false := v ⟨4,by decide⟩
  rw [beforePlace,show 21+512*(r:Int)-t=aim r-2*(t:Int) by unfold aim;omega,g.one] at a
  contradiction

private theorem output (a b : Bool) (i : Fin alarm.pattern.length) :
    (evolve (window a b true) 2).testBit (17+i.val)=alarm.pattern.get i := by
  have u : ∀ (a b : Bool) (i : Fin 6),
      (evolve (window a b true) 2).testBit (17+i.val)=alarm.pattern.get i := by
    decide +kernel
  exact u a b i

theorem Ready.contact (h : Ready x 0 m y) :
    ¬alarm.fires (place x 0) ∧ ¬alarm.fires (run (place x 0) 1) ∧
    alarm.fires (run (place x 0) 2) := by
  have v : Has x (-2) 70 (Contact.window (bit y) (bit (y/2)) true) := h.window
  refine ⟨?_,?_,?_⟩
  · intro f
    have a : x 20=false := f ⟨3,by decide⟩
    have z : x 20=true := h.mark
    rw [z] at a;contradiction
  · intro f
    have a : run (place x 0) 1 18=true := f ⟨1,by decide⟩
    have p := v.after (m:=20) 1 (by decide) 19 (by decide)
    have g : (evolve (Contact.window (bit y) (bit (y/2)) true) 1).testBit 19=false := by
      cases bit y <;> cases bit (y/2) <;> decide
    rw [g] at p
    rw [beforePlace] at a
    have z : false=true := p.trans a
    contradiction
  intro i
  have hi : i.val<6 := i.isLt
  have g := v.after (m:=23) 2 (by decide) (17+i.val) (by omega)
  rw [output] at g
  rw [beforePlace,frame,show alarm.start=17 by rfl,
      show (17:Int)+i.val+512*↑(0:Nat)-↑(2:Nat)+↑(2:Nat)= -2+↑(2:Nat)+↑(17+i.val:Nat) by omega]
  exact g.symm

theorem Ready.first (h : Ready x r m y) :
    alarm.fires (run (place x r) (512*r+2)) ∧
    ∀ t<512*r+2, ¬alarm.fires (run (place x r) t) := by
  have a := h.iter r (by omega)
  rw [Nat.sub_self] at a
  obtain ⟨u,v,w⟩ := a.contact
  constructor
  · rw [run_add,posted _ _ _ (Nat.le_refl _),Nat.sub_self]
    exact w
  intro t ht
  rcases (show t<512*r ∨ t=512*r ∨ t=512*r+1 by omega) with l|rfl|rfl
  · exact h.silent t l
  · rw [posted _ _ _ (Nat.le_refl _),Nat.sub_self]
    exact u
  rw [run_add,posted _ _ _ (Nat.le_refl _),Nat.sub_self]
  exact v

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
