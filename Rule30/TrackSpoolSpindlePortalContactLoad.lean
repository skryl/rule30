import Rule30.TrackSpoolSpindlePortalContactSource

/-!
The suffix below a program is a freely writable array even in
initial, prewound coordinates. Replacing the suffix is exactly an
ordinary load with some other register. The earlier part of the
program and its two possible selector values are unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open Race

def OpenLoad (f : Tape → Tape) (w : Nat) : Prop :=
  ∀ {m : Nat} {x s : Tape}, (∀i,i<w+m → x i=f s i) →
    ∃z, f z=x ∧ ∀i,i<m → z i=s i

namespace OpenLoad
variable {f g : Tape → Tape} {u v : Nat}

theorem comp (a : OpenLoad f u) (b : OpenLoad g v) :
    OpenLoad (fun s=>f (g s)) (u+v) := by
  intro m x s h
  rw [Nat.add_assoc] at h
  obtain ⟨t,r,w⟩ := a (s:=g s) h
  obtain ⟨z,p,q⟩ := b w
  exact ⟨z,(congrArg f p).trans r,q⟩

theorem blank : OpenLoad (fun s=>s) 0 := by
  intro m x s h
  exact ⟨x,rfl,fun i l=>h i (by omega)⟩

theorem head (p : Tape) (w : Nat) : OpenLoad (Rec.concat p w) w := by
  intro m x s h
  refine ⟨drop x w,?_,?_⟩
  · funext i
    by_cases e : i<w
    · rw [h i (by omega),Rec.concat,Rec.concat,if_pos e,if_pos e]
    rw [Rec.concat,if_neg e,drop,Nat.add_sub_cancel' (by omega)]
  intro i l
  rw [drop,h _ (by omega),Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]

theorem scan (t : Trace) : OpenLoad (Repeat.unscan t) 0 := by
  intro m x s h
  refine ⟨fillTrace t x,Repeat.unpacked t x,?_⟩
  intro i l
  rw [fillLocalMany h t i (by omega),Repeat.packed]

theorem plate (p : Tape) (w : Nat) (t : Trace) :
    OpenLoad (fun s=>Rec.concat p w (Repeat.unscan t s)) w := comp (head p w) (scan t)

theorem order (b d : Bool) : OpenLoad (Guard.order b d) 908 :=
  comp (plate (Guard.bits b).testBit 195 (train pulse [] 9))
    (plate minusBits.testBit 713 (train pulse [] (Guard.spend d)))

theorem op (o : Op) : OpenLoad o.slot o.width := by
  cases o with
  | basic c => rcases c with ⟨b,d⟩;exact comp (order b false) (order d true)
  | test p => exact comp (head Restart.fork.testBit 11) (plate (Race.word p) 713 (train pulse [] 33))
  | add p => exact plate (Race.word p) 713 (train pulse [] 33)

theorem script (v : List Op) : OpenLoad (Restart.load v) (Restart.span v) := by
  induction v with
  | nil => exact blank
  | cons o v ih => exact comp (op o) ih

theorem adapter (v : List Op) :
    OpenLoad (fun s=>Renew.adapter .keep (Restart.load v s)) (19+Restart.span v) :=
  comp (plate (Renew.Op.keep.word).testBit 19 (pulse.take 4)) (script v)

end OpenLoad

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
