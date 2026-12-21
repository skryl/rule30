import Rule30.TrackSpoolSpindlePortalShadeJunctionPad
import Rule30.TrackSpoolSpindlePortalShadeBinaryCount

/-!
The spacer retains a live incoming count and a low marker. The west
of the spacer can hold any new script. Its true time-zero preparation
uses only the standard periodic inverse profile for that date.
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

def zeros (r : Nat) := List.replicate r false
def stock (t : Nat) (s : Tape) := Restart.load (script (zeros (repeats t))) s
def out (t : Nat) := t+495*repeats t

theorem empty (r : Nat) : Binary.Field.tally (zeros r) false=0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Binary.Field.tally,zeros,List.replicate_succ,List.count_cons] at *
    exact ih

theorem literal (r : Nat) (s : Tape) : ∀j<713*r,Binary.Field.line (zeros r) s j=Race.tail j := by
  induction r with
  | zero => intro j h;omega
  | succ r ih =>
    intro j h
    rw [zeros,List.replicate_succ,Binary.Field.line,←show zeros r=List.replicate r false from rfl]
    by_cases p : j<713
    · rw [Rec.concat,if_pos p,Race.tail,Stage.periodic,Nat.mod_eq_of_lt p]
      rfl
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 713≤j)
    rw [Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left,ih v (by omega)]
    simp only [Race.tail,Stage.periodic,Nat.add_mod_left]

theorem padding (d : drop x n=stock t s) : Holds x n t := by
  rw [stock,Binary.Field.loaded] at d
  intro j h
  exact (congrFun d j).trans (literal _ _ _ h)

theorem run (h : Restart.At (steps x t) n (i,false) (stock t s)) :
    Restart.At (steps x (out t)) (n+span t) (i,false) s := by
  obtain ⟨v,z,p,q⟩ := Binary.Field.run (zeros (repeats t)) false i
  have e := Restart.execute (n:=n) (s:=s) h v
  rw [z,empty,Nat.add_zero,p,q,zeros,List.length_replicate,←steps_add] at e
  exact e

theorem late_eq (r : Nat) (s : Tape) :
    late r s=Repeat.unscan (train pulse [] (33*r)) s := by
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [late,ih,Nat.mul_succ,append_train,concat]
    rfl

theorem tail (w : List Bool) (s : Tape) :
    drop (Binary.Field.line w s) (713*w.length)=s := by
  induction w with
  | nil =>
    funext j
    simp only [Binary.Field.line,List.length_nil,Nat.mul_zero,drop,Nat.zero_add]
  | cons b w ih =>
    rw [Binary.Field.line,List.length_cons,Nat.mul_succ,Nat.add_comm,Rec.split,Rec.tail,ih]

theorem suffix (h : drop (steps x t) n=stock t s) :
    drop x (n+span t)=Repeat.unscan (period (out t)) s := by
  have p := setup (padding h)
  rw [Rec.split (steps x t),h,stock,Binary.Field.loaded] at p
  have l : span t=713*(zeros (repeats t)).length := by simp [span,zeros]
  rw [l,tail,←l,zeros,List.length_replicate,late_eq] at p
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  have z : period (out t)=train pulse [] (33*repeats t)++period t := by
    rw [period,period,out,show (t+495*repeats t)/15=33*repeats t+t/15 by omega,
      show (t+495*repeats t)%15=t%15 by omega,append_train,List.append_assoc]
  rw [z,concat]
  exact p

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
