import Rule30.DoubleRelayBlocksOrder

/-!
Physical compilation uses only direct copies of the input bits in
headers and remainder digits. It does not form the logical action
list or compute either balance.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape)
open Fixed (Bits)

def stripe (op : Tape) : Bits → Nat → Tape
  | [],_ => []
  | b::bs,j => header b++copies op j (stripe op bs (2*j))

def deck : Bits → Tape
  | [] => [0,0]
  | b::bs =>
    stripe unit bs 1 ++ (header b++tail b) ++ stripe back bs 1 ++ back ++ deck bs

theorem repeated (o : Token) (j : Nat) :
    stream (List.replicate j o)=copies o.tape j [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,expand,ih,copies]

theorem earnTape (b : Bool) (j : Nat) :
    stream (earn b j)=copies unit j [] := by
  cases b <;> rw [earn,repeated] <;> rfl

theorem payTape (b s : Bool) (j : Nat) (e : 0<j) :
    stream (pay b s j)=copies back j [] := by
  cases j with
  | zero => omega
  | succ j =>
    cases b with
    | false => rw [pay,if_neg (by decide),repeated];rfl
    | true =>
      cases s with
      | true => rw [pay,if_pos rfl,if_pos rfl,repeated];rfl
      | false => rw [pay,if_pos rfl,if_neg (by decide),expand,repeated];rfl

theorem ysTape (bs : Bits) (j : Nat) : stream (ys bs j)=stripe unit bs j := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    rw [ys,expand,streamJoin,earnTape,ih,stripe,←Fixed.copyJoin];rfl

theorem xsTape (bs : Bits) (j : Nat) (s : Bool) (e : 0<j) :
    stream (xs bs j s)=stripe back bs j := by
  induction bs generalizing j s with
  | nil => rfl
  | cons b bs ih =>
    rw [xs,expand,streamJoin,payTape _ _ _ e,ih _ _ (by omega),stripe,←Fixed.copyJoin];rfl

theorem physical (bs : Bits) (active : Bool) (ok : active=false → any bs=false) :
    stream (plan bs active)=deck bs := by
  induction bs generalizing active with
  | nil => rfl
  | cons b bs ih =>
    have z := ih (any bs) id
    have a : stream [.hear b,middle active b]=header b++tail b := by
      cases active with
      | true => simp [stream,middle,Token.tape,center,Part.block]
      | false =>
        have h := ok rfl
        have l : b=false := by cases b <;> simp_all [any]
        subst b;rfl
    have r : stream [close (any bs)]=back := by cases any bs <;> rfl
    rw [plan,records,route]
    change stream (_++_++_++_++plan bs (any bs))=_
    rw [streamJoin,streamJoin,streamJoin,streamJoin,a,r,z,ysTape,xsTape _ _ _ (by decide)]
    rfl

theorem configured (bs : Bits) : stream (plan bs true)=deck bs :=
  physical _ _ (by simp)

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
