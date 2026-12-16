import Rule30.ForwardLoomCycleStrike

/-! One fixed western strip per raw group, followed by the
compulsory sentinel. Only parity changes the frame template. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def raw : Bool → Word → Word
  | o,[] => Cycle.frame o true
  | o,b::w => Cycle.frame o b++raw (!o) w

def rail (o : Bool) (w : Word) := Recall.pre (raw o w) Probe.settle
def scan (o : Bool) (w : Word) (x : Nat) := build (rail o w) x
def afterFrame (o : Bool) : Word → Rail
  | [] => Probe.settle
  | _::w => rail (!o) w

theorem readHead (o : Bool) (w : Word) (x : Nat) :
    scan o w x=Recall.line (Cycle.frame o (arg w)) (afterFrame o w) x := by
  cases w
  · rfl
  unfold scan rail
  rw [raw,Recall.append]
  rfl

theorem length (o : Bool) (w : Word) : (raw o w).length=54*(w.length+1) := by
  induction w generalizing o with
  | nil => exact size _ _
  | cons b w ih =>
    rw [raw,List.length_append,size,ih,List.length_cons,Nat.mul_succ _ (w.length+1)]
    omega

theorem go {o q c : Bool} {x : Nat} (h : low (home (q ^^ o)) x)
    (e : hit q c=false) (w : Word) :
    ∃y,low (home (turn q c ^^ (!o))) y ∧
      Route (scan o (c::w) x) 27 (scan (!o) w y) := by
  rw [readHead]
  exact ⟨_,(stepFrame o e h).2,Walk.motion (stepFrame o e) (rhythmFrame _ _) (size _ _) h _⟩

def Answer (X : Row) (lead : Nat) : Option Nat → Prop
  | none => Cycle.Safe X
  | some i => Strike X (27*i+lead)

theorem Route.prolong {X Y : Row} {n lead : Nat} {z : Option Nat}
    (g : Route X n Y) (a : Answer Y lead z) :
    Answer X (n+lead) z := by
  cases z with
  | none => exact g.safe a
  | some i =>
    rw [Answer,show 27*i+(n+lead)=n+(27*i+lead) by omega]
    exact g.strike a

theorem Route.advance {X Y : Row} {n lead : Nat} {z : Option Nat}
    (g : Route X n Y) (a : Answer Y 11 z) (e : n+11=27+lead) :
    Answer X lead (z.map Nat.succ) := by
  cases z with
  | none => exact g.safe a
  | some i =>
    change Strike X (27*i.succ+lead)
    rw [show 27*i.succ+lead=n+(27*i+11) by omega]
    exact g.strike a

theorem response {o q : Bool} {x : Nat} (h : low (home (q ^^ o)) x) (w : Word) :
    Answer (scan o w x) 11 (first q w) := by
  induction w generalizing o q x with
  | nil =>
    rw [readHead]
    cases q
    · exact loud h _
    have g := Walk.motion (stepFrame o (q:=true) (c:=true) rfl) (rhythmFrame _ _)
      (n:=27) (size _ _) h Probe.settle
    exact g.safe (resting _)
  | cons c w ih =>
    rw [first]
    split
    · rename_i e
      cases q <;> cases c <;> try contradiction
      rw [readHead]
      exact loud h _
    rename_i e
    obtain ⟨y,k,t⟩ := go h (Bool.eq_false_iff.mpr e) w
    exact t.advance (ih k) rfl

end Rule30.ForwardLoom.Cycle
