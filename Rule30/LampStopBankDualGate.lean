import Rule30.LampStopBankDualSlot

/-!
Complement the physical cell at a retained position. After this
one edit, every later action boundary exposes precisely the original
pair with its high bit reversed. This includes the actual input of
the stationary alarm table.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo (Action advance)
open TrackSpool.Duo.Twins
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2600000

def tick (i : Nat) := stamp i+16838
def site (n l : Nat) := port n (l+1)-5935
def trial (x : Row) (n i l t : Nat) :=
  if t<tick i then run x t
  else run (Wheel.Edit.flip (run x (tick i)) (site n l)) (t-tick i)

theorem only (x : Row) (n i l : Nat) (j : Int) :
    trial x n i l (tick i) j≠run x (tick i) j ↔ j=site n l := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site n l <;> simp [h]

theorem stock (n : Nat) (d : Bool) (v : List Action) (f : Quad.Q → Bool) :
    Wheel.west (time n) (script (load d::v) f)=
      Wheel.tape (port n (v.length+1)) (Wheel.compile (move (load d)))
        (Wheel.west (time n) (script v f)) := by
  have s : script (load d::v) f=Wheel.compile (move (load d))++script v f := by
    simp only [script,orders,List.flatMap_cons,List.append_assoc]
  rw [Wheel.west,total,List.length_cons,s,Wheel.tape_append,Wheel.size,Wheel.west,total]
  rw [show Wheel.origin (time n) (Bank.width (v.length+1))-935*↑(8:Nat)=
    Wheel.origin (time n) (Bank.width v.length) by unfold Wheel.origin Bank.width;omega]
  rfl

variable {x : Row} (u v : List Action) (f : Quad.Q → Bool) (d : Bool)
  (h : ∀r<cut (u++load d::v).length,x r=Bank.board zero (u++load d::v) f r)
include h

theorem exposed :
    let n := (u++load d::v).length
    run x (tick u.length) (site n v.length)=(d && !(scan zero u).lo) := by
  obtain ⟨a,g⟩ := openReady zero u (load d::v) f h
  rw [List.length_cons] at a
  rw [List.length_cons,stock] at g
  have e := read a g
  rw [←run_add] at e
  exact e

variable (lit : run x (tick u.length) (site (u++load d::v).length v.length)=true)
include lit

theorem returned :
    let n := (u++load d::v).length
    let y := Wheel.Edit.flip (run x (tick u.length)) (site n v.length)
    let b := Pair.changed (advance (load d) (scan zero u))
    Wheel.Edge (run y 4338) (port n v.length) .a (pack b) ∧
      ∀r<port n v.length,run y 4338 r=Wheel.west (time n) (script v f) r := by
  obtain ⟨a,g⟩ := openReady zero u (load d::v) f h
  rw [List.length_cons] at a
  rw [List.length_cons,stock] at g
  have e := recover a g ((exposed u v f d h).symm.trans lit)
  rw [changed,←run_add,show port (u++load d::v).length (v.length+1)-7480=
    port (u++load d::v).length v.length by unfold port Wheel.origin Bank.width;omega] at e
  exact e

theorem fires (t : Nat) :
    let n := (u++load d::v).length
    detector.fires (trial x n u.length v.length t) ↔
      t=date n ∧ f (Pair.changed (scan zero (u++load d::v)))=true := by
  dsimp only
  rw [trial]
  split
  · rw [openFires _ _ _ h]
    have k : tick u.length<date (u++load d::v).length := by
      unfold date Dock.date HiddenTile.Turn.report tick stamp time Bank.width
      rw [List.length_append,List.length_cons];omega
    simp only [show ¬t=date (u++load d::v).length by omega,false_and]
  obtain ⟨e,g⟩ := returned u v f d h lit
  rw [port,←total v f] at e g
  have r := Wheel.Edit.resume (t:=4338) (k:=tick u.length)
    (by rw [total,time,Bank.width,Bank.width,List.length_append,List.length_cons,tick,stamp];omega)
    e g (t-tick u.length)
  rw [Nat.sub_add_cancel (by omega),trigger,Pair.opposite] at r
  rw [join,scan];exact r

omit h lit in
theorem downstream (w : List Action)
    (a : ∀r<cut (u++load d::(v++w)).length,
      x r=Bank.board zero (u++load d::(v++w)) f r)
    (l : run x (tick u.length) (site (u++load d::(v++w)).length (v++w).length)=true) :
    let n := (u++load d::(v++w)).length
    let i := u.length+1+v.length
    let y := trial x n u.length (v++w).length
    let b := Pair.changed (scan zero (u++load d::v))
    observed y n i w.length=b ∧
      (b.lo=false → y (High.tick i) (High.site n w.length)=b.hi) := by
  obtain ⟨e,g⟩ := returned u (v++w) f d a l
  have eq : script (v++w) f=orders v++script w f := by
    simp only [script,orders,List.flatMap_append,List.append_assoc]
  rw [Wheel.west,total,eq,Wheel.tape_append] at g
  obtain ⟨r,s⟩ := Wheel.flow e g
  let n := (u++load d::(v++w)).length
  let i := u.length+1+v.length
  let b := Pair.changed (scan zero (u++load d::v))
  have loc : port n (v++w).length-935*↑(8*v.length:Nat)=port n w.length := by
    unfold port Wheel.origin Bank.width;rw [List.length_append];omega
  have state : scan (Pair.changed (advance (load d) (scan zero u))) v=b := by
    rw [Pair.opposite];dsimp only [b];rw [join,scan]
  rw [Bank.count,act,loc,state] at r
  rw [Bank.count,←port,loc] at s
  obtain ⟨op,k,m,_⟩ := nonempty w f
  rw [m,Wheel.tape] at s
  have path (t : Nat) :
      trial x n u.length (v++w).length (stamp i+t)=
        run (run (run (Wheel.Edit.flip (run x (tick u.length)) (site n (v++w).length))
          4338) (2647*(8*v.length))) t := by
    rw [trial,if_neg (by unfold tick stamp i;omega),←run_add,←run_add,
      show stamp i+t-tick u.length=4338+2647*(8*v.length)+t by unfold tick stamp i;omega,Nat.add_assoc]
  constructor
  · obtain ⟨g1,g2⟩ := (Wheel.Raw.active r s).shows
    dsimp only [observed]
    rw [path,g1,g2,low,high]
  intro empty
  rw [High.lowZero b empty] at r
  have k := (Wheel.Alternate.slot r s).1
  dsimp only [High.tick]
  rw [path]
  exact k

end Rule30.LampStop.Bank.Dual
