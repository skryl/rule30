import Rule30.DoubleRelaySlopeGates

/-!
Sum actual enabled debit or credit slots. The resulting credit
count plus the written low bit is exactly the next Y. The debit
count agrees with that Y minus its arithmetic remainder.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At site flow)
open Frame (Role)
open Fixed (Bits)

def rate (up q : Bool) := if up then 1+q.toNat else 2+q.toNat+q.toNat

def permitted (up : Bool) (r : Role) : Prop :=
  if up then r=.credit false ∨ r=.credit true ∨ r=.last
  else r=.debit false ∨ r=.debit true

def units (x : Row) (s : Int) :=
  match Frame.read x s with
  | .credit true | .last => 1+(pulse x s 2).toNat
  | .debit true => 2+(pulse x s 2).toNat+(pulse x s 3).toNat
  | _ => 0

def count : Nat → Row → Int → Nat
  | 0,_,_ => 0
  | n+1,x,s => units x s+count n (run x 143) (s-99)

variable {m : Nat} {x : Row} {q up : Bool} {r : Role} {p : List Role} {bs : Bits}

theorem singleFrame (h : At m x (Frame.deck (r::p)) q) (e : permitted up r) :
    units x (site m (Frame.deck (r::p)).length)=r.token.role.length*rate up q ∧
    At m (run x 143) (Frame.deck p) q := by
  have a := Frame.next h
  rw [units,(Frame.localRead h).1]
  cases up
  · change r=.debit false ∨ r=.debit true at e
    rcases e with rfl|rfl
    · exact ⟨by rw [show (Role.debit false).token.role.length=0 by rfl,Nat.zero_mul],a⟩
    have z := taps h (.inl rfl)
    rw [z.1,z.2,show (Role.debit true).token.role.length=1 by rfl,Nat.one_mul]
    exact ⟨rfl,by cases q <;> exact a⟩
  change r=.credit false ∨ r=.credit true ∨ r=.last at e
  rcases e with rfl|e
  · exact ⟨by rw [show (Role.credit false).token.role.length=0 by rfl,Nat.zero_mul],a⟩
  have z := taps h (.inr e)
  rcases e with rfl|rfl <;>
    simp only [z.1,show (Role.credit true).token.role.length=1 by rfl,
      show Role.last.token.role.length=1 by rfl,Nat.one_mul] <;>
    exact ⟨rfl,by cases q <;> exact a⟩

theorem strip (p : List Role) (z : List Role) (e : ∀ r∈p,permitted up r)
    (h : At m x (Frame.deck (p++z)) q) :
    count p.length x (site m (Frame.deck (p++z)).length)=(Frame.parts p).length*rate up q := by
  induction p generalizing x with
  | nil => simp [count,Frame.parts]
  | cons r p ih =>
    rw [List.cons_append] at h ⊢
    have a := singleFrame h (e r (by simp))
    rw [List.length_cons,count,a.1,Frame.drift,ih (fun k l => e k (by simp [l])) a.2,
      Frame.card,List.length_append,Nat.add_mul]

theorem good (bs : Bits) (j : Nat) :
    (∀ r∈Frame.debit bs j,permitted false r) ∧ (∀ r∈Frame.credit bs j,permitted true r) := by
  induction bs generalizing j with
  | nil => simp [Frame.debit,Frame.credit]
  | cons b bs ih =>
    have a := ih (2*j)
    rw [Frame.credit]
    simp only [Frame.debit,List.forall_mem_append,a.1,and_true]
    split <;> simp only [List.forall_mem_append,a.2,and_true] <;>
      cases b <;> simp [List.mem_replicate,permitted] <;> first | exact a.1 | exact a

theorem credited (e : bs=[] ∨ Frame.Peak bs) (h : At m x (Frame.deck (Frame.suffix bs)) q) :
    let s := site m (Frame.deck (Frame.suffix bs)).length
    q.toNat+count (Frame.credit bs 1).length x s=amount (value bs) q := by
  have f := strip _ (Frame.plan bs) (good bs 1).2 h
  have a : (Frame.parts (Frame.credit bs 1)).length=value bs := by
    rcases e with rfl|e
    · rfl
    rw [Frame.credits e 1 (by decide),Nat.mul_one,List.length_append,List.length_replicate,
      List.length_singleton]
    have := e.pos
    omega
  dsimp only [Frame.suffix]
  rw [f,a]
  cases q <;> simp [amount,rate] <;> omega

theorem debited {b : Bool} (h : At m x (Frame.deck (Frame.plan (b::bs))) q) :
    let s := site m (Frame.deck (Frame.plan (b::bs))).length
    count (Frame.debit bs 1).length x s+amount b.toNat q=amount (value (b::bs)) q := by
  rw [Frame.unfoldPlan] at h ⊢
  have f := strip _ _ (good bs 1).1 h
  dsimp only
  rw [f,Frame.debits,Nat.mul_one,List.length_replicate,value]
  cases q <;> simp [rate,amount] <;> omega

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
