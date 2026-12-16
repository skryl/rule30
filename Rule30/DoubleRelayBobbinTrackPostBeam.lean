import Rule30.DoubleRelayBobbinTrackLatchDuoEastLock

/-! Repeat a left edge on a row whose right half has a moving period.
The appointment uses the period, a travel distance, a public bit
and a repetition count. It does not use a tap or a head clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open Latch.Duo.East.Blank (Holds bar column)
set_option Elab.async false

def width (q d : Nat) := 4*q+2*d+6
def period (q d : Nat) := q*2^width q d
def base (q : Nat) (b : Bool) := q*b.toNat+1
def date (q d k : Nat) (b : Bool) := base q b+period q d*k
def anchor (q d k : Nat) (b : Bool) : Int := ↑(date q d k b)-↑(2*q+2:Nat)
def post (q d k : Nat) (b : Bool) : Int := anchor q d k b-↑d
def travel (q d s : Nat) (b : Bool) := d+2*q-(s+2*(q*b.toNat))

variable {x : Row} {q d s k j : Nat} {b : Bool}

theorem scene (r : Holds x 0 q) {a : Int}
    (l : ↑(date q d k b+j:Nat)-↑(width q d)≤a) :
    run x (date q d k b+j) a=run x (base q b+j) (a-↑(period q d*k:Nat)) := by
  have h : (0:Int)-↑(width q d) ≤ a-↑(period q d*k:Nat)-↑(base q b+j:Nat) := by
    unfold date at l;omega
  have u := (r.extend (width q d)).copy k _ _ h
  change run x (base q b+j+period q d*k)
    (a-↑(period q d*k:Nat)+↑(period q d*k:Nat))=_ at u
  rwa [Int.sub_add_cancel,Nat.add_right_comm] at u

theorem second (g : Center.Edge x (-↑s)) (t : Nat) :
    run x (t+1) (-↑s-↑t)=true := by
  have e := g.after t
  rw [run,Rule30.step,e.1,e.2 _ (by omega)]
  rfl

theorem third (g : Center.Edge x (-↑s)) (t : Nat) :
    run x (t+2) (-↑s-↑t)=false := by
  have u := (g.after (t+1)).1
  rw [run,Rule30.step,show -↑s-↑t-1=-↑s-↑(t+1:Nat) by omega,u,second g]
  rfl

theorem corners (g : Center.Edge x (-↑s)) {t : Nat} (l : 2≤t) :
    bar x t (-↑s-↑t)=[false,true,true,false] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' l
  have a := g.after (i+2)
  rw [bar,a.2 _ (by omega),a.1,show -↑s-↑(i+2:Nat)+1=-↑s-↑(i+1:Nat) by omega,
    second g (i+1),show -↑s-↑(i+2:Nat)+2=-↑s-↑i by omega,third g]

theorem remote (r : Holds x 0 q) (l : j≤d+2*q+2) :
    run x (date q d k b+j) (post q d k b) =
      run x (base q b+j) (↑(base q b)-↑(2*q+2:Nat)-↑d) := by
  rw [scene r (l:=by unfold post anchor width;omega)]
  congr 1
  unfold post anchor date
  omega

/-- The first high at this observation site follows a clock depending only
on the location of the leftmost high, even for an arbitrary right side. -/
theorem first (g : Center.Edge x (-↑s)) (r : Holds x 0 q) (d k : Nat)
    (u : s+2*(q*b.toNat)≤2*q) :
    (∀j, j<travel q d s b → run x (date q d k b+j) (post q d k b)=false) ∧
    run x (date q d k b+travel q d s b) (post q d k b)=true := by
  constructor
  · intro j l
    unfold travel at l
    rw [remote r (by omega)]
    apply (g.after _).2
    unfold base;omega
  rw [remote r (by unfold travel;omega),
    show (↑(base q b):Int)-↑(2*q+2:Nat)-↑d= -↑s-↑(base q b+travel q d s b:Nat)
      by unfold base travel;omega]
  exact (g.after _).1

theorem recorded (g : Center.Edge x (-↑s)) (r : Holds x 0 q) (k : Nat)
    (u : s+2*(q*b.toNat)≤2*q) (v : 1≤travel q d s b) :
    column x (date q d k b+travel q d s b) (post q d k b)=[false,true,true,false] := by
  obtain ⟨f,h⟩ := first g r d k u
  rw [column,show date q d k b+travel q d s b-1 =
    date q d k b+(travel q d s b-1) by omega,f _ (by omega),h,
    Nat.add_assoc,Nat.add_assoc,
    remote r (by unfold travel;omega),remote r (by unfold travel;omega),
    show (↑(base q b):Int)-↑(2*q+2:Nat)-↑d= -↑s-↑(base q b+travel q d s b:Nat)
      by unfold base travel;omega,
    ←Nat.add_assoc,←Nat.add_assoc,second g,third g]

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
