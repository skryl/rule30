import Rule30.WatchHeadRenew

/-!
Use the existing two-count machine at 1/64 of the displacement,
exchanging the sides supplying the lengths. Only the two natural
numbers, address and half phase are relevant here. The two auxiliary
bits in Counts do not participate in the port or its decoder.
-/
namespace Rule30.HeadRenew
open HeadBalances (Counts amount amount_eq measure)
open HeadSplit (odd)

def lower (s : Counts) := -(s.right/64)-6
def upper (s : Counts) := (-s.left)/64-10
def base (s : Counts) := upper s-9

def unpack (v : Row) (l r : Int) :=
  (amount ((r+10)*64) (v (r-8)),amount ((-l-6)*64) (v (r-7)),v (r-6))

structure Holds (v : Row) (s : Counts) : Prop where
  edge : Center.Edge v (lower s)
  port : Port v (base s) (odd s.a) (odd s.b) s.q

theorem move (s : Counts) : lower s.next=lower s-8 ∧ base s.next=base s+8 ∧
    upper s.next=upper s+8 := by
  rw [lower,base,upper,base,lower,upper,s.edges.1,s.edges.2]
  omega

theorem room (s : Counts) : lower s<base s := by
  have h := s.bounds
  unfold lower base upper
  omega

theorem calibrated (s : Counts) :
    (upper s+10)*64=measure s.a (!s.q) s.half ∧
    (-lower s-6)*64=measure s.b s.q s.half := by
  simp only [upper,lower,Counts.left,Counts.right,HeadBalances.measure,Int.neg_neg]
  cases s.q <;> cases s.half <;> simp <;> omega

variable {v : Row} {s : Counts}

theorem Holds.read (h : Holds v s) :
    unpack v (lower s) (upper s)=(s.a,s.b,s.q) := by
  obtain ⟨⟨a,b,_⟩,q⟩ := h.port.read
  rw [unpack,(calibrated s).1,(calibrated s).2,
    show upper s-8=base s+1 by unfold base;omega,
    show upper s-7=base s+2 by unfold base;omega,
    show upper s-6=base s+3 by unfold base;omega,
    a,b,q,amount_eq,amount_eq]

theorem Holds.extreme (h : Holds v s) :
    v (upper s)=true ∧ ∀ i>upper s, v i=false := by
  have u := h.port.top
  rwa [base,Int.sub_add_cancel] at u

theorem Holds.step (h : Holds v s) : Holds (run v 8) s.next := by
  constructor
  · rw [(move s).1];exact h.edge.after 8
  have tr (n : Nat) (p : Bool) : odd (n+p.toNat)=(odd n ^^ p) := by
    cases p <;> simp [HeadSplit.parity]
  rw [(move s).2.1,Counts.next,tr,tr]
  exact h.port.advance

theorem Holds.always (h : Holds v s) (m : Nat) :
    Holds (run v (8*m)) (s.iterate m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Nat.mul_succ,run_add,Counts.iterate];exact ih.step

theorem positions (s : Counts) (m : Nat) :
    lower (s.iterate m)=lower s-8*m ∧ upper (s.iterate m)=upper s+8*m := by
  induction m with
  | zero => simp [Counts.iterate]
  | succ m ih =>
    rw [Counts.iterate,(move _).1,(move _).2.2,ih.1,ih.2]
    omega

theorem Holds.keep (h : Holds v s) :
    let old := unpack v (lower s) (upper s)
    let new := unpack (run v 8) (lower s-8) (upper s+8)
    new.1=old.1+(!old.2.2).toNat ∧ new.2.1=old.2.1+old.2.2.toNat ∧
    new.2.2=(!old.2.2) ∧
    (if old.2.2 then new.1=old.1 else new.2.1=old.2.1) := by
  dsimp only
  rw [←(move s).1,←(move s).2.2,h.read,h.step.read]
  cases e : s.q <;> simp [Counts.next,e]

theorem Holds.choice (h : Holds v s) (e : s.half=false) (p : Bool) :
    Holds (HeadSplit.put v (base s+3) p) {s with q:=p} := by
  have a : lower {s with q:=p}=lower s := by simp [lower,Counts.right,HeadBalances.measure,e]
  have b : base {s with q:=p}=base s := by simp [base,upper,Counts.left,HeadBalances.measure,e]
  have j := room s
  constructor
  · rw [a]
    constructor
    · rw [HeadSplit.put,if_neg (by omega),h.edge.1]
    intro i hi
    rw [HeadSplit.put,if_neg (by omega),h.edge.2 i hi]
  rw [b]
  exact h.port.choice p

end Rule30.HeadRenew
