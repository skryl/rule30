import Rule30.CompassSpanTape

/-!
A signal delivered in the first strobe interval of a recognized
launch may use the present row alone for output. Even one whole
instruction late, a marked-one step can be inverted on the tape.
These are conditional readout theorems. They do not supply a trigger.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Span
open Center (Edge)
open Plan (Target)
open Pulse (Word)
open CTS (Config next)
open Ruler (frame)

theorem later {x : Row} {w t B : Nat} (h : Edge x (-↑w-2))
    (g : covers (frame x t) B) : width (frame x t) B=w+2*t := by
  apply measure g
  have f := h.after t
  refine ⟨?_,fun i l => f.2 _ (by omega)⟩
  rw [frame,show -↑(w+2*t:Nat)-2+↑t= -↑w-2-↑t by omega]
  exact f.1

theorem stable {P s t : Nat} (d : t<P) :
    (2*(P*s)+2*t)/(2*P)=2*(P*s)/(2*P) := by
  rw [←Nat.mul_assoc,Nat.mul_add_div (by omega : 0<2*P),
    Nat.div_eq_of_lt (show 2*t<2*P by omega),Nat.add_zero,
    Nat.mul_div_cancel_left _ (by omega : 0<2*P)]

def before (p : Target) (after : Word) : Word :=
  true :: after.take (after.length-(p.prog.rules p.mark).length)

theorem restore {p : Target} {c : Config p.prog} (a : p.marked c) :
    before p (next c).tape=c.tape := by
  obtain ⟨z,l⟩ := a
  cases h : c.tape with
  | nil => rw [h] at l; contradiction
  | cons b w =>
    rw [h,List.head?_cons,Option.some.injEq] at l
    subst b
    simp [next,h,before,z]

namespace Binary

theorem sample {p : Target} {c : Config p.prog} {x : Row} {B t : Nat}
    (h : Queue.State c x) (g : covers (frame x t) B) (d : t<(Queue.panel p.prog).P) :
    decode p.prog.size (Queue.panel p.prog).P (width (frame x t) B)=(c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  have f := binaryEdge p.prog j c.tape
  let W := 2*((Queue.panel p.prog).P*Queue.launch j c.tape)
  have u : covers (Queue.install p.prog j c.tape) (W+2) := fun _ l =>
    f.2 _ (by unfold W at l;omega)
  have r := recover (c:=c) ⟨j,a,rfl⟩ u
  rw [binaryWidth u] at r
  rw [later f g]
  unfold decode content position at r ⊢
  rw [stable d]
  exact r

theorem previous {p : Target} {c : Config p.prog} {x : Row} {B t : Nat}
    (a : p.marked c) (h : Queue.State (next c) x)
    (g : covers (frame x t) B) (d : t<(Queue.panel p.prog).P) :
    before p (decode p.prog.size (Queue.panel p.prog).P (width (frame x t) B)).2=c.tape := by
  rw [sample (p:=p) h g d]
  exact restore a

end Binary

namespace Hex

theorem sample {p : Target} {c : Config p.prog} {x : Row} {B t : Nat}
    (h : Ring.State (p:=p) c x) (g : covers (frame x t) B) (d : t<32) :
    decode (width (frame x t) B)=(c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  have f := hexEdge j c.tape
  let W := 64*Ring.launch j c.tape
  have u : covers (Ring.row j c.tape) (W+2) := fun _ l =>
    f.2 _ (by unfold W at l;omega)
  have r := recover (p:=p) (c:=c) ⟨j,a,rfl⟩ u
  rw [hexWidth u] at r
  rw [later f g]
  unfold decode content position at r ⊢
  have z := stable (s:=Ring.launch j c.tape) d
  rw [←Nat.mul_assoc,show 2*32=64 from rfl] at z
  rw [z]
  exact r

theorem previous {p : Target} {c : Config p.prog} {x : Row} {B t : Nat}
    (a : p.marked c) (h : Ring.State (p:=p) (next c) x)
    (g : covers (frame x t) B) (d : t<32) :
    before p (decode (width (frame x t) B)).2=c.tape := by
  rw [sample (p:=p) h g d]
  exact restore a

end Hex
end Rule30.Rotor.Front.Pair.Compass.Span
