import Rule30.DoubleRelayFramePairPlan

/-!
A finite literal prefix drives the original credit strip and all
later Fold levels. This links the raw moving observer to the entire
unbounded source run from independent natural registers.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site flow)
open Fixed (Bits)

def deck (xs bs : Bits) (b l : Bool) := tape (start xs bs b l)++Frame.deck (Frame.suffix bs)
def count (a w : Nat) := 2^a+Frame.count w
def width (a w : Nat) := 11*count a w

theorem strand (ps : List Task) (q : Bool) :
    (tape ps).length=11*ps.length ∧ flow (tape ps) q=send ps q := by
  induction ps generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    change (p.record++tape ps).length=_ ∧ flow (p.record++tape ps) q=_
    rw [List.length_append,cost,(ih q).1,List.length_cons,joined,effect,(ih _).2,send]
    exact ⟨by omega,rfl⟩

theorem bankSize (u : Task) (bs : Bits) (j : Nat) :
    (bank u bs j).length+j=j*2^bs.length := by
  induction bs generalizing j with
  | nil => simp [bank]
  | cons b bs ih =>
    rw [bank,List.length_append,List.length_replicate,List.length_cons,Nat.pow_succ,
      Nat.mul_comm (2^bs.length),←Nat.mul_assoc,Nat.mul_comm j 2]
    have := ih (2*j)
    omega

theorem frames (xs bs : Bits) (b l : Bool) :
    (start xs bs b l).length+(Frame.suffix bs).length=count xs.length (b::bs).length := by
  have a := bankSize .turn xs 1
  have g := bankSize .debit bs 1
  have t := (Frame.strip bs 1 (by decide)).1
  rw [Nat.one_mul] at a g t
  have e := Frame.frames (b::bs)
  rw [Frame.unfoldPlan,List.length_append,List.length_cons] at e
  rw [start,List.length_append,List.length_cons,List.length_append,List.length_singleton,
    Frame.suffix,count]
  omega

theorem exactSize (xs bs : Bits) (b l : Bool) :
    (deck xs bs b l).length=width xs.length (b::bs).length := by
  rw [deck,List.length_append,(strand _ false).1,Frame.length,←Nat.mul_add,frames]
  rfl

variable {m n : Nat} {x : Row} {q b l : Bool} {ds : Tape} {xs bs : Bits} {ps : List Task}
variable {rs : List Item}

theorem walk (h : At m x (tape ps++ds) q) :
    At m (run x (143*ps.length)) ds (send ps q) := by
  have a := consume h
  rw [(strand _ q).1,(strand _ q).2,←Nat.mul_assoc] at a
  exact a

theorem join (h : At m x (tape ps++ds) q)
    (g : Observed (run x (143*ps.length)) (site m ds.length) n rs) :
    Observed x (site m (tape ps++ds).length) (ps.length+n) (messages ps q++rs) := by
  induction ps generalizing x q with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact g
  | cons p ps ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add] at g
    change At m x ((p.record++tape ps)++ds) q at h
    rw [List.append_assoc] at h
    have a := active h
    have v := ih (move h) g
    rw [←drift m p] at v
    change Observed x (site m ((p.record++tape ps)++ds).length) _ _
    rw [List.append_assoc,List.length_cons,Nat.succ_add,messages,List.append_assoc,←a.2]
    exact .step a.1 v

theorem outcome (e : bs=[] ∨ Frame.Peak bs) (xs : Bits) (b l : Bool) :
    flow (deck xs bs b l) false=mix (tm (value (l::b::bs))) (low (value xs)) := by
  rw [deck,joined,(strand _ _).2,(program xs bs b l).2,Frame.result e,answer]

theorem complete (e : bs=[] ∨ Frame.Peak bs) (h : At m x (deck xs bs b l) false) :
    ∃ rs : List Item,
      Observed x (site m (deck xs bs b l).length) (count xs.length (b::bs).length) rs ∧
      Run (entry (value xs) (value (l::b::bs))) rs
        (finish (mix (tm (value (l::b::bs))) (low (value xs)))) := by
  rw [deck] at h
  have a := walk h
  obtain ⟨p,z⟩ := program xs bs b l
  rw [z] at a
  obtain ⟨r,c,v⟩ := Frame.observeTail e a
  have t := join h (legacy rfl a c)
  rw [frames] at t
  have f := p.join (baseRun v)
  rw [answer] at f
  exact ⟨_,t,f⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
