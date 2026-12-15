import Rule30.DoubleRelayBlocksCount

/-!
The real source visits exactly the activated representatives.
The controller never computes the full count. The count proofs
explain which unbounded configurations its finite labels describe.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Fixed (Bits)

inductive Order : Part → List Part → Prop
  | stop : Order .finish [.finish]
  | next {k j : Part} {r : List Part} (e : k.resume=some j)
      (h : Order j r) : Order k (k.tiny::r)

theorem tinyBlock (k : Part) : k.tiny.block=k.block := by
  cases k with
  | finish => rfl
  | credit r h => cases r <;> rfl
  | debit a n b => cases n <;> rfl

theorem Order.contents {k : Part} {r : List Part} (e : Order k r) :
    clean r=k.tape := by
  induction e with
  | stop => rfl
  | @next k j r v h ih =>
    change k.tiny.block++clean r=k.tape
    rw [tinyBlock,ih,k.split,Part.rest,v]

theorem earnAll (a n : Nat) (b : Bool) {p : List Part} (h : Order (Part.arrive (a+n)) p) :
    Order (.debit a n b) (List.replicate n work++center b::p) := by
  induction n generalizing a with
  | zero => exact Order.next (k:=.debit a 0 b) rfl h
  | succ n ih =>
    apply Order.next (k:=.debit a (n+1) b) (j:=.debit (a+1) n b) rfl
    exact ih (a+1) (by rwa [show a+1+n=a+(n+1) by omega])

theorem giveAll (r h : Nat) {p : List Part}
    (g : Order (.debit 0 ((r+1+h)/2) (Wire.low (r+1+h))) p) :
    Order (.credit r h) (List.replicate r give++last::p) := by
  induction r generalizing h with
  | zero =>
    rw [show 0+1+h=h+1 by omega] at g
    exact Order.next (k:=.credit 0 h) rfl g
  | succ r ih =>
    apply Order.next (k:=.credit (r+1) h) (j:=.credit r (h+1)) rfl
    exact ih (h+1) (by rwa [show r+1+(h+1)=r+1+1+h by omega])

theorem ordered (b : Bool) (bs : Bits) :
    Order (.debit 0 (value bs) b) (roles (plan (b::bs) true)) := by
  induction bs generalizing b with
  | nil =>
    rw [raised]
    exact earnAll _ _ _ .stop
  | cons c bs ih =>
    rw [raised]
    apply earnAll
    rw [Nat.zero_add,positive]
    have u := ih c
    have t := Fixed.tailValue c bs
    rw [show Part.debit 0 (value bs) c=Part.debit 0 (value (c::bs)/2) (Wire.low (value (c::bs))) by rw [t.1,t.2]] at u
    cases v : value (c::bs) with
    | zero => exact .stop
    | succ n =>
      rw [v] at u
      rw [if_pos (decide_eq_true (by omega))]
      exact giveAll n 0 u

theorem setup (b q : Bool) (bs : Bits) {m : Nat} {x : Row}
    (h : Wire.At m x (stream (plan (b::bs) true)) q) :
    Fixed.Live m (begin 0 (value (q::b::bs))) x := by
  have f := fits (plan (b::bs) true)
  rw [(ordered b bs).contents] at f
  have g := Fixed.start (k:=.debit 0 (value bs) b) (q:=q) (m:=m) (x:=x) ⟨_,h,f⟩
  rw [value,value,show q.toNat+2*(b.toNat+2*value bs)=sum (sum (value bs) b) q by
    unfold sum;omega]
  exact g

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
