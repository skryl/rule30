import Rule30.DoubleRelayFramePairObserver

/-!
The X part is supplied by binary literals with weights 1, 2, 4,
and so on. The first Y strip has the same form. Only the source
proof counts the active frames.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Fixed (Bits)
open Wire (At Tape site flow)

def bank (u : Task) : Bits → Nat → List Task
  | [],_ => []
  | b::bs,j => List.replicate j (if b then u else .idle)++bank u bs (2*j)

def start (xs bs : Bits) (b l : Bool) :=
  bank .turn xs 1++(.leave::(bank .debit bs 1++[.bias b l]))

def tape (ps : List Task) := ps.flatMap Task.record

def send : List Task → Bool → Bool
  | [],q => q
  | p::ps,q => send ps (p.act q)

def messages : List Task → Bool → List Item
  | [],_ => []
  | p::ps,q => p.emit q++messages ps (p.act q)

inductive Many (u : Task) : Nat → List Task → Prop where
  | nil : Many u 0 []
  | idle {n p} (a : Many u n p) : Many u n (.idle::p)
  | more {n p} (a : Many u n p) : Many u (n+1) (u::p)

variable {ps vs : List Task} {u : Task} {n k : Nat}

theorem Many.join (h : Many u n ps) (e : Many u k vs) : Many u (n+k) (ps++vs) := by
  induction h with
  | nil => simpa using e
  | idle _ ih => exact .idle ih
  | more _ ih => rw [Nat.succ_add];exact .more ih

theorem Many.repeat (u : Task) (b : Bool) (j : Nat) :
    Many u (if b then j else 0) (List.replicate j (if b then u else .idle)) := by
  induction j with
  | zero => cases b <;> exact .nil
  | succ j ih =>
    cases b
    · exact .idle ih
    exact .more ih

theorem many (u : Task) (bs : Bits) (j : Nat) : Many u (value bs*j) (bank u bs j) := by
  induction bs generalizing j with
  | nil => rw [value,Nat.zero_mul];exact .nil
  | cons b bs ih =>
    rw [Blocks.radix,bank]
    exact (Many.repeat u b j).join (ih _)

theorem combined (ps vs : List Task) (q : Bool) :
    send (ps++vs) q=send vs (send ps q) ∧
    messages (ps++vs) q=messages ps q++messages vs (send ps q) := by
  induction ps generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.cons_append,send,messages,send,messages,(ih _).1,(ih _).2,List.append_assoc]
    exact ⟨rfl,rfl⟩

theorem transfer (v : Many .turn n ps) (q : Bool) (y : Nat) :
    Run (test q n y) (messages ps q) (test (Layout.flip q n) 0 y) ∧
    send ps q=Layout.flip q n := by
  induction v generalizing q with
  | nil => exact ⟨.nil _,rfl⟩
  | idle _ ih => exact ih q
  | @more n p _ ih =>
    rw [Clock.alternate]
    exact ⟨(turn n y q).join (ih (!q)).1,(ih (!q)).2⟩

theorem collect (v : Many .debit n ps) (q : Bool) (a y : Nat) :
    Run (drain q a (y+4*n)) (messages ps q) (drain q (a+n) y) ∧ send ps q=q := by
  induction v generalizing a with
  | nil => rw [Nat.mul_zero];exact ⟨.nil _,rfl⟩
  | idle _ ih => exact ih _
  | @more n p _ ih =>
    rw [show y+4*(n+1)=y+4*n+4 by omega,show a+(n+1)=a+1+n by omega]
    exact ⟨(debit a (y+4*n) q).join (ih (a+1)).1,(ih (a+1)).2⟩

def low (a : Nat) := Layout.flip false a
def carried (a : Nat) (b l : Bool) := mix b (mix l (low a))

theorem program (xs bs : Bits) (b l : Bool) :
    let p := start xs bs b l
    let r := carried (value xs) b l
    Run (entry (value xs) (value (l::b::bs))) (messages p false)
      (lift (Frame.scan (value bs) r)) ∧ send p false=r := by
  have h := many .turn xs 1
  have g := many .debit bs 1
  rw [Nat.mul_one] at h g
  obtain ⟨a,c⟩ := transfer h false (value (l::b::bs))
  obtain ⟨e,v⟩ := collect g (low (value xs)) 0 (sum b.toNat l)
  rw [Nat.zero_add,show sum b.toNat l+4*value bs=value (l::b::bs) by
    rw [value,value];unfold sum;omega] at e
  have f := ((a.join (leave _ _)).join e).join (bias _ _ b l)
  change send _ false=low (value xs) at c
  dsimp only [start]
  rw [(combined _ _ _).1,(combined _ _ _).2,c,send,messages,show Task.leave.act (low (value xs))=
      low (value xs) from rfl,(combined _ _ _).1,(combined _ _ _).2,v]
  simp only [messages,send,List.append_nil,List.append_assoc] at f ⊢
  exact ⟨f,rfl⟩

theorem answer (a : Nat) (bs : Bits) (b l : Bool) :
    mix (tm (value bs)) (carried a b l)=mix (tm (value (l::b::bs))) (low a) := by
  rw [Fixed.addBit l,Fixed.addBit b,carried]
  cases tm (value bs) <;> cases b <;> cases l <;> cases low a <;> rfl

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
