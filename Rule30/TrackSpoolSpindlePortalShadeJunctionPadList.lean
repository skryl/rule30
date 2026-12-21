import Rule30.TrackSpoolSpindlePortalShadeJunctionPadWire

/-!
Any finite number of sum-and-test stages on a single line. The
terminal low counter bit is an actual Rule 30 cell. Program sizes
and dates are fixed by the list of block lengths, before any data
or predicate is chosen.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
namespace Pad
variable {t r m : Nat} {v : List Op} {w : List Bool}
open Binary.Field (script late)
variable {f : Query}

abbrev Block := List Bool × Query
abbrev Code := List Block

def compile : Nat → Code → Tape → Tape
  | _,[],s => s
  | t,(w,f)::g,s => stage t w f (compile (endAt t w.length) g s)
def eval : Nat → Code → Nat
  | i,[] => i
  | i,(w,f)::g => eval (result i w f) g
def clock : Nat → Code → Nat
  | t,[] => t
  | t,(w,_)::g => clock (endAt t w.length) g
def endRay : Nat → Nat → Code → Nat
  | n,_,[] => n
  | n,t,(w,_)::g => endRay (address n t w.length) (endAt t w.length) g

theorem join (g h : Code) (t : Nat) (s : Tape) :
    compile t (g++h) s=compile t g (compile (clock t g) h s) := by
  induction g generalizing t with
  | nil => rfl
  | cons b g ih =>
    rcases b with ⟨w,f⟩
    rw [List.cons_append,compile,compile,clock,ih]

theorem execute {g : Code} (h : Ready x t n i (compile t g s)) :
    Ready x (clock t g) (endRay n t g) (eval i g) s := by
  induction g generalizing n i t with
  | nil => exact h
  | cons b g ih =>
    rcases b with ⟨w,f⟩
    rw [compile] at h
    rw [clock,endRay,eval]
    exact ih (cycle h)

theorem increase (n t : Nat) (g : Code) : n≤endRay n t g ∧ t≤clock t g := by
  induction g generalizing n t with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons b g ih =>
    rcases b with ⟨w,_⟩
    have h := ih (address n t w.length) (endAt t w.length)
    rw [clock,endRay]
    exact ⟨Nat.le_trans (by unfold address port;omega) h.1,
      Nat.le_trans (by unfold endAt out boundary entered;omega) h.2⟩

theorem reported (h : Ready x t n i s) :
    steps x t (n-1)=decide (i≠0) := by
  have p := h.live.1
  have f := (Race.Guard.pair h.live.2.1).1
  have u : (state (push (steps x t)) (n-1+1)).bit=steps x t (n-1) :=
    congrFun (RingScan.recover _) _
  rw [Nat.sub_add_cancel (by omega),f] at u
  cases i
  · exact u.symm
  · exact u.symm

def tape (g : Code) : Tape :=
  Rec.concat (fun _=>false) 3 (Renew.adapter .keep (compile 4 g (fun _=>false)))
def size (g : Code) := endRay 22 4 g
def date (g : Code) := clock 4 g
def row (g : Code) := RingScan.row (fun j=>if j<size g then tape g j else false)
def cell (g : Code) (t j : Nat) := Rule30.run (row g) t (↑t-↑j)

theorem init (g : Code) :
    Ready (tape g) 4 22 0 (compile 4 g (fun _=>false)) := by
  have a : drop (tape g) (2+1)=Renew.adapter .keep (compile 4 g (fun _=>false)) := Rec.tail ..
  obtain ⟨h,q⟩ := Renew.release (by decide) a
  refine ⟨⟨by decide,h,q⟩,?_⟩
  rw [show (22:Nat)=3+19 by rfl,Rec.split,a,Renew.adapter,Rec.tail]
  rfl

theorem raw (g : Code) (t j : Nat) (l : j<size g) : cell g t j=steps (tape g) t j := by
  have e : ∀j<size g,(if j<size g then tape g j else false)=tape g j := fun _ p=>if_pos p
  have q := through e t _ l
  conv at q => lhs; rw [←run_eq,atTime,Cascade.frame,Int.zero_add]
  exact q

theorem finite (g : Code) (j : Int) (e : j≤ -↑(size g) ∨ 0<j) : row g j=false := by
  rw [row,RingScan.row]
  split
  · rfl
  rw [if_neg (by omega)]

theorem answer (g : Code) : cell g (date g) (size g-1)=decide (eval 0 g≠0) := by
  have e : 22≤size g := (increase 22 4 g).1
  rw [raw g _ _ (by omega)]
  exact reported (execute (init g))

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
