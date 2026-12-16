import Rule30.TrackPointerNotice

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {p q : Nat → Int} {n b s t a c : Nat}

theorem Timer.replace (g : Timer p b a c n) (h : Same p q n) : Timer q b a c n := by
  obtain ⟨r,s,t,x,k,v,z,w,y,j,l,e⟩ := g
  have x' : t≤k := by obtain ⟨_,_,_,_⟩ := l;omega
  have k' : s≤t := j.1.1
  have := e.exact
  have := w.1
  refine ⟨r,s,t,x,k,v.replace ?_,z,w.replace ?_,y,j,l,e⟩ <;>
    intro i g <;> exact sameRecord h (by omega)

theorem Wait.after {v : Word} {e : Bool} (z : Wait p a c v n e) : c≤n := by
  unfold Wait at z
  split at z <;> omega

theorem Wait.replace {v : Word} {e : Bool} (z : Wait p a c v n e) (l : a<c)
    (h : Same p q n) : Wait q a c v n e := by
  have d := z.after
  unfold Wait at *
  split at z <;> rename_i f
  · rw [if_pos f]
    have x : choice p a c=choice q a c := by rw [choice,choice,head,head,h _ d,h _ (by omega : a≤n)]
    have r : choice q a c≤n := by unfold choice;split <;> omega
    rw [x,sameRecord h r] at z
    exact z
  rw [if_neg f]
  exact ⟨z.1,z.2.1.replace h,z.2.2⟩

variable {P : CTS.Program} {r u : State P}

theorem Cycle.replace (g : Cycle p s r t u) (h : Same p q t) : Cycle q s r t u := by
  obtain ⟨x,y,a,c,v,w,z,f⟩ := g
  have l := v.order.2
  have e := f.after
  have b := h _ (show a≤t by omega)
  have d := h c e
  have j := f.replace l h
  rw [sameRecord h (show a≤t by omega),head,b,d] at w
  rw [TrackNeedle.update,head,b,d] at j
  rw [later,b,d] at z
  exact ⟨x,y,a,c,v.replace (h.cut e),w,z,j⟩

theorem Notice.replace (a : Notice p s r n) (h : Same p q n) : Notice q s r n := by
  induction a with
  | now e => exact .now e
  | next m f ih => exact .next (m.replace (h.cut f.later)) (ih h)

def Ack (P : CTS.Program) (x : Row) (n : Nat) :=
  ∃p,(∀s,s≤n → Edge (Ruler.frame x s) (p s)) ∧ Notice p 0 (Init P p) n

theorem test {x : Row} (g : Stream x p) :
    Ack P x n ↔ Notice p 0 (Init P p) n := by
  constructor
  · rintro ⟨q,e,y⟩
    have a : Same q p n := fun _ l => unique (e _ l) (g _)
    have b := y.replace a
    rw [show Init P q=Init P p by unfold Init;rw [a 0 (Nat.zero_le _)]] at b
    exact b
  exact fun z => ⟨p,fun _ _ => g _,z⟩

theorem iff_halts {u : Word} (h : u≠[]) (P : CTS.Program) :
    (∃n,Ack P (encode u) n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,r⟩
    exact verified h ((test (installed u)).mp r) (initial h P)
  intro l
  obtain ⟨n,a⟩ := total h (initial h P) l
  exact ⟨n,(test (installed u)).mpr a⟩

end Rule30.TrackPointer
