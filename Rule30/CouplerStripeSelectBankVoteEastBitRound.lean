import Rule30.CouplerStripeSelectBankVoteEastBitChoice

/-! Each source is followed by its receiver at the
very next clock return. A rising or falling K enters the next
round, and the target has the same logical value at every write. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def start (b : Bool) (n : Nat) := before b n+date
def ask (b : Bool) (n : Nat) := before b n+(date+date)
def saved (x : Row) (b : Bool) := if b then x (-19) ^^ x (-18) else !x (-19)

structure Pair (x : Row) (b : Bool) (n r : Nat) (c : Bool) : Prop where
  source : Wire x (start b n) (b ^^ key x b n)
  prior : start b n+14<ask b n
  nextClock : ∀t : Nat,start b n<t → t<ask b n → ¬East.Clock x t
  transport : Unmasked x (start b n+14) (ask b n)
  received : Receive x (ask b n) b (key x b n) (data x b n)
  reused : right x (ask b n) (-18)=Rise.second x (start b n) 8 true
  written : right x (ask b n+1) (-19)=saved x b
  result : Choice x (ask b n) b (key x b n) (data x b n) r c
  renewed : key x b (n+1)=(!key x b n) ∧ data x b (n+1)=(data x b n ^^ b)

variable {x : Row} {b : Bool} {n r : Nat} {c : Bool}

theorem consecutive (h : State x b) (n t : Nat) (l : start b n<t) (u : t<ask b n) :
    ¬East.Clock x t := by
  intro z
  obtain ⟨i,_,e⟩ := (clocks h _).mp z
  unfold start before span date at l
  unfold ask before span date at u
  unfold date at e
  cases b <;> simp at l u <;> omega

theorem savedBit (h : State x b) (n : Nat) :
    right x (ask b n+1) (-19)=saved x b := by
  have r : Receive x (ask b n) b (key x b n) (data x b n) := receive (active h n)
  obtain ⟨p,q⟩ := memory h n
  rw [r.write,p,q,Depth.bit,saved]
  exact (show ∀z k b a : Bool,(z ^^ (b && a) ^^ b ^^ nand b (k ^^ a))=
    (if b then z ^^ k else !z) by decide) _ _ _ _

theorem pair (h : State x b) (e : ∃i,Flow.Edge x i) (n : Nat) :
    ∃r c,Pair x b n r c := by
  have v := active h n
  have w : Wire x (start b n) (b ^^ key x b n) := wire v
  have d : Receive x (ask b n) b (key x b n) (data x b n) := receive v
  obtain ⟨i,a,f,g⟩ := incoming v e
  exact ⟨i,a,w,by unfold start ask date;omega,consecutive h n,unmasked v,
    d,d.third.trans w.xor.symm,savedBit h n,choice d f g,transition h n⟩

theorem allClocks (h : State x true) (t : Nat) :
    East.Clock x t ↔ ∃n,t=start true n ∨ t=ask true n := by
  rw [clocks h]
  simp only [start,ask,before,span,if_true,date]
  constructor
  · rintro ⟨m,l,rfl⟩
    exact ⟨(m-1)/2,by omega⟩
  rintro ⟨n,e|e⟩
  · exact ⟨2*n+1,by omega,by omega⟩
  exact ⟨2*n+2,by omega,by omega⟩

theorem selected (p : Pair x true n r c) :
    (r=9 ↔ Rise.second x (start true n) 8 true=true) ∧
      (10≤r ↔ Rise.second x (start true n) 8 true=false) := by
  rw [p.source.xor]
  cases e : key x true n with
  | false =>
    have := (p.result.near rfl e).1
    simp [this]
  | true =>
    have := (p.result.far rfl e).1
    simp
    omega

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
