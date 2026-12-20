import Rule30.LampStopBankSiftSlot

/-!
Raw output and intervention inside a token of an arbitrary action
bank. A later, separately chosen cut exposes the altered low bit.
The diagnostic is a single complement followed by ordinary Rule 30.
-/
namespace Rule30.LampStop.Bank.Sift
open TrackSpool.Duo (Action)
open TrackSpool.Quad (Q)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2500000

def tick (i : Nat) := stamp i+19526
def site (n l : Nat) := port n (l+1)-6845
def trial (x : Row) (n i l t : Nat) :=
  if t<tick i then run x t
  else run (Wheel.Edit.flip (run x (tick i)) (site n l)) (t-tick i)

theorem only (x : Row) (n i l : Nat) (j : Int) :
    trial x n i l (tick i) j≠run x (tick i) j ↔ j=site n l := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site n l <;> simp [h]

theorem tail (n : Nat) (d : Bool) (v : List Action) (f : Q → Bool) :
    Wheel.west (time n) (script (token d::v) f)=
      Wheel.tape (port n (v.length+1)) (Wheel.compile (move (token d)))
        (Wheel.west (time n) (script v f)) := by
  have s : script (token d::v) f=Wheel.compile (move (token d))++script v f := by
    simp only [script,orders,List.flatMap_cons,List.append_assoc]
  rw [Wheel.west,total,List.length_cons,s,Wheel.tape_append,Wheel.size,Wheel.west,total]
  rw [show Wheel.origin (time n) (width (v.length+1))-935*↑(8:Nat)=
    Wheel.origin (time n) (width v.length) by unfold Wheel.origin width;omega]
  rfl

variable {x : Row} (q : Q) (u v : List Action) (f : Q → Bool) {b : Bool}
  (z : scan q u=⟨b,false⟩)
include z

theorem exposed (d : Bool) (h : ∀r<cut (u++token d::v).length,
    x r=board q (u++token d::v) f r) :
    let n := (u++token d::v).length
    run x (tick u.length) (site n v.length)=(d && (b ^^ d)) := by
  obtain ⟨a,g⟩ := openReady q u (token d::v) f h
  rw [z,List.length_cons] at a
  rw [List.length_cons,tail] at g
  have e := read a g
  rw [←run_add] at e
  exact e

variable (h : ∀r<cut (u++token true::v).length,
    x r=board q (u++token true::v) f r)
include h

theorem returned :
    let n := (u++token true::v).length
    let y := Wheel.Edit.flip (run x (tick u.length)) (site n v.length)
    Wheel.Edge (run y 1650) (port n v.length) .a (pack ⟨b,false⟩) ∧
      ∀r<port n v.length,run y 1650 r=Wheel.west (time n) (script v f) r := by
  obtain ⟨a,g⟩ := openReady q u (token true::v) f h
  rw [z,List.length_cons] at a
  rw [List.length_cons,tail] at g
  have e := recover a g rfl
  rw [changed,←run_add,show port (u++token true::v).length (v.length+1)-7480=
    port (u++token true::v).length v.length by unfold port Wheel.origin width;omega] at e
  exact e

theorem fires (t : Nat) :
    let n := (u++token true::v).length
    detector.fires (trial x n u.length v.length t) ↔
      t=date n ∧ f (scan ⟨b,false⟩ v)=true := by
  dsimp only
  rw [trial]
  split
  · rw [openFires _ _ _ h]
    have k : tick u.length<date (u++token true::v).length := by
      unfold date Dock.date HiddenTile.Turn.report tick stamp time width
      rw [List.length_append,List.length_cons];omega
    simp only [show ¬t=date (u++token true::v).length by omega,false_and]
  obtain ⟨e,g⟩ := returned q u v f z h
  rw [port,←total v f] at e g
  have r := Wheel.Edit.resume (t:=1650) (k:=tick u.length)
    (by rw [total,time,width,width,List.length_append,List.length_cons,tick,stamp];omega)
    e g (t-tick u.length)
  rw [Nat.sub_add_cancel (by omega),trigger] at r
  exact r

omit h in
theorem downstream (w : List Action)
    (a : ∀r<cut (u++token true::(v++w)).length,
      x r=board q (u++token true::(v++w)) f r) :
    let n := (u++token true::(v++w)).length
    let j := u.length+1+v.length
    trial x n u.length (v++w).length (Bank.tick j) (Bank.site n w.length)=
      (scan ⟨b,false⟩ v).lo := by
  obtain ⟨e,g⟩ := returned q u (v++w) f z a
  have eq : script (v++w) f=orders v++script w f := by
    simp only [script,orders,List.flatMap_append,List.append_assoc]
  rw [Wheel.west,total,eq,Wheel.tape_append] at g
  obtain ⟨l,m⟩ := Wheel.flow e g
  let n := (u++token true::(v++w)).length
  have loc : port n (v++w).length-935*↑(8*v.length:Nat)=port n w.length := by
    unfold port Wheel.origin width;rw [List.length_append];omega
  rw [count,act,loc] at l
  rw [count,←port,loc] at m
  obtain ⟨op,r,d,_⟩ := nonempty w f
  rw [d,Wheel.tape] at m
  have c := (Wheel.Edit.slot l m).1
  rw [←run_add,←run_add,low] at c
  dsimp only
  rw [trial,if_neg (by unfold Bank.tick tick stamp;omega),
    show Bank.tick (u.length+1+v.length)-tick u.length=1650+2647*(8*v.length)+117 by
      unfold Bank.tick tick stamp;omega]
  exact c

end Rule30.LampStop.Bank.Sift
