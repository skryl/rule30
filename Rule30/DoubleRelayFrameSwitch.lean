import Rule30.DoubleRelayFrameInput

/-!
One physical selector controls the actual last remainder instruction.
The add label increments Y. The keep label tests and decrements Y,
taking the zero exit. X is the unchanged total of completed debits.
Both continuations reach the same scan with different low digits.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Bits)
open Blocks (Program Report labels clean Order)

def suffix (bs : Bits) := credit bs 1++plan bs
def opening (bs : Bits) := (0:OutPort.Digit)::deck (suffix bs)
def choice (n : Nat) (r : Bool) : State := ⟨if r then .add else .keep,n,0⟩
def scan (n : Nat) (r : Bool) : State := ⟨.scan,n,r.toNat⟩

variable {m : Nat} {bs : Bits} {x : Row} {r q b : Bool}

theorem choose (n : Nat) (r : Bool) :
    table (choice n r).pc=(if r then .incY .scan else .decY .scan .scan) ∧
    dispatch (choice n r)=((if r then .add else .keep),if r then none else some true,.scan) ∧
    Two.step table (choice n r)=scan n r := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

theorem remainder (n : Nat) (b q : Bool) :
    (Part.debit n 0 b).during q 4=choice n (mix b q) ∧
    (Part.debit n 0 b).gate q 4=mix b q := by
  cases b <;> cases q <;> exact ⟨rfl,rfl⟩

theorem continuation (e : bs=[] ∨ Peak bs) :
    Order (Part.arrive (value bs)) (parts (suffix bs)) := by
  rcases e with rfl|e
  · exact .stop
  cases bs with
  | nil => exact False.elim (e.nonempty rfl)
  | cons b bs =>
    have u : bs=[] ∨ Peak bs := by
      cases e with
      | one => exact .inl rfl
      | more _ p => exact .inr p
    have g := ordered b bs u
    have t := Fixed.tailValue b bs
    rw [show Part.debit 0 (value bs) b=Part.debit 0 (value (b::bs)/2) (Wire.low (value (b::bs))) by
      rw [t.1,t.2]] at g
    rw [suffix,join,credits e 1 (by decide),Nat.mul_one,List.append_assoc]
    cases z : value (b::bs) with
    | zero => have := e.pos;omega
    | succ k =>
      rw [z] at g
      exact Blocks.giveAll k 0 g

theorem place (e : bs=[] ∨ Peak bs) :
    Fixed.Fit (Fold.levels (value bs)) (deck (suffix bs)) := by
  have h := fits (suffix bs)
  rw [(continuation e).contents,Part.landing] at h
  exact h

theorem result (e : bs=[] ∨ Peak bs) (r : Bool) :
    flow (deck (suffix bs)) r=mix (tm (value bs)) r := by
  rw [(place e).flow,carries]

theorem counted (e : bs=[] ∨ Peak bs) (h : At m x (deck (suffix bs)) r) :
    Fixed.Live m (scan (value bs) r) x := by
  have a := place e
  rw [←Part.landing] at a
  have z := Fixed.start (k:=Part.arrive (value bs)) (q:=r) (m:=m) (x:=x) ⟨_,h,a⟩
  rw [Part.transfer] at z
  exact z

theorem observeTail (e : bs=[] ∨ Peak bs) (h : At m x (deck (suffix bs)) r) :
    ∃ rs : List Report,
      Observed x (site m (deck (suffix bs)).length) (suffix bs).length rs ∧
      Program (scan (value bs) r) rs (final (mix (tm (value bs)) r)) := by
  have a := (continuation e).program r
  rw [Part.transfer,←(fits _).flow,result e] at a
  have no (ts : Bits) (j : Nat) : Role.judge ∉ credit ts j := by
    induction ts generalizing j with
    | nil => simp [credit]
    | cons b ts ih => rw [credit];split <;> simp [ih]
  have z : Role.judge ∉ credit bs 1++levels bs := by simp [no,noStop]
  rw [suffix,plan,←List.append_assoc] at h
  rw [suffix,plan,←List.append_assoc] at a ⊢
  exact ⟨_,trace z h,a⟩

structure Branch (m : Nat) (x : Row) (bs : Bits) (r : Bool) : Prop where
  signal : x (site m (opening bs).length)=r
  live : Fixed.Live m (choice (value bs) r) x
  op : table (choice (value bs) r).pc=(if r then .incY .scan else .decY .scan .scan)
  step : Two.step table (choice (value bs) r)=scan (value bs) r
  emitted : At m (run x 13) (deck (suffix bs)) r
  used : Fixed.Live m (scan (value bs) r) (run x 13)
  future : ∃ rs : List Report,
    Observed (run x 13) (site m (deck (suffix bs)).length) (suffix bs).length rs ∧
    Program (scan (value bs) r) rs (final (mix (tm (value bs)) r))

theorem branch (e : bs=[] ∨ Peak bs) (h : At m x (opening bs) r) :
    Branch m x bs r := by
  have d : At m (run x 13) (deck (suffix bs)) r := h.copy
  refine ⟨h.bit,?_,(choose _ _).1,(choose _ _).2.2,d,counted e d,observeTail e d⟩
  let k := Part.debit (value bs) 0 false
  have a : k.during r 4=choice (value bs) r := (remainder _ false r).1
  have p : k.gate r 4=r := (remainder _ false r).2
  have t : k.suffix 4=0::Fold.levels (value bs) := by
    unfold k
    rw [Part.suffix,Part.rest,Part.resume]
    simp only [Part.landing]
    rfl
  rw [←a]
  apply Fixed.Live.active (k:=k) (q:=r) (i:=4) (show 4<5 by decide)
  rw [t,p]
  exact ⟨_,h,Fixed.Fit.digit (place e)⟩

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
