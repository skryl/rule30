import Rule30.DoubleRelayBobbinCrossBanks

/-! A one-bit source diagnostic. The initial and edited tapes have
the same length, phase and suffix. Lowering the high of just the first
generated X skips one A and switches the operation used by every B.
The choice of instruction persists into the entire following X bank. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
set_option Elab.async false

def bit (b : Bool) (x y : Nat) := atPhase cancel false
  ([b,false,false,false,false,false,false,false]++firstWord (pair x y))
def selected (b : Bool) (x y : Nat) := pair (x+b.toNat) y
def delay (b : Bool) := if b then 0 else 8
def high (b : Bool) (x y : Nat) := decide ((x+b.toNat)%2≠y%2)
def sent (b : Bool) (x y i : Nat) := 12*x+4*y+8*i+11+4*b.toNat

theorem installed (x y : Nat) : bit true x y=first cancel (pair (x+1) y) := rfl

theorem reroute (b : Bool) (x y t : Nat) :
    iterateSource CTS.next (bit b x y) (delay b+t)=
      iterateSource CTS.next (first cancel (selected b x y)) t := by
  rw [Code.plus]
  cases b
  · have a : iterateSource CTS.next (bit false x y) 8=first cancel (pair x y) := by
      have e := Code.passBy (p:=program cancel) (slot false)
        [false,false,false,false,false,false,false,false] (firstWord (pair x y))
      rw [show Code.emit (p:=program cancel) (slot false)
        [false,false,false,false,false,false,false,false]=[] from rfl,List.append_nil] at e
      exact e
    exact congrArg (fun c => iterateSource CTS.next c t) a
  rfl

theorem outcome (b : Bool) (x y : Nat) :
    Halts CTS.next CTS.halted (bit b x y) ↔ x+b.toNat≠y ∨ x+b.toNat=0 := by
  rw [haltsAfter _ (delay b)]
  have h := reroute b x y 0
  rw [Nat.add_zero] at h
  rw [h]
  exact unequal _ _

theorem phase (b : Bool) (x y : Nat) :
    (turn cancel (selected b x y)).p=high b x y := by
  rw [selected,high]
  by_cases h : (x+b.toNat)%2=y%2
  · rw [matched _ _ h,decide_eq_false (by omega)];rfl
  rw [mismatch _ _ h,decide_eq_true h]

theorem fourthAt (b : Bool) (x y i : Nat) :
    sent b x y i=delay b+(bTime cancel (selected b x y)+8*i+3) := by
  cases b <;> simp [selected,sent,delay,bTime,mid,pair,ticks,scale] <;> omega

theorem switchedB (b : Bool) (x y i : Nat) (l : i<up y) :
    writes cancel (bit b x y) (sent b x y i) (if high b x y then [] else Y) := by
  have z : (mid cancel (selected b x y)).y=up y := by
    simp [selected,mid,pair,expand,up]
  have w := bWrite cancel (selected b x y) i (by rw [z];exact l)
  rw [phase] at w
  rw [writes,fourthAt,Nat.add_assoc (delay b),reroute,reroute]
  cases e : high b x y <;> rw [e] at w <;> exact w

theorem switchedX (b : Bool) (x y i : Nat)
    (l : i<(turn cancel (selected b x y)).x) :
    writes cancel (bit b x y) (delay b+(cost cancel (selected b x y)+8*i))
      (if high b x y then [] else A) := by
  have w := xWrite cancel (turn cancel (selected b x y)) i l
  rw [phase] at w
  rw [writes,Nat.add_assoc (delay b),reroute,reroute,Nat.add_assoc,Code.plus,
    Code.plus _ (cost cancel (selected b x y)) (8*i+1),step]
  cases e : high b x y <;> rw [e] at w <;> exact w

theorem opposite (x y : Nat) : high false x y=(!high true x y) := by
  rw [Bool.eq_iff_iff]
  simp [high]
  omega

theorem intervention (x k : Nat) (h : 0<x) :
    let r := raised x k
    let q := iterateSource CTS.next (first cancel (pair x x)) (clock cancel (pair x x) k)
    q=bit true (r-1) r ∧ ¬Halts CTS.next CTS.halted q ∧
    Halts CTS.next CTS.halted (bit false (r-1) r) ∧
    ∀i<up r,writes cancel q (sent true (r-1) r i) Y ∧
      writes cancel (bit false (r-1) r) (sent false (r-1) r i) [] := by
  dsimp only
  have z := more x k h
  have a : raised x k-1+1=raised x k := by omega
  have w : high true (raised x k-1) (raised x k)=false := by simp [high,a]
  rw [reached,together,←show bit true (raised x k-1) (raised x k)=
      first cancel (pair (raised x k) (raised x k)) by rw [installed,a]]
  refine ⟨rfl,by rw [outcome];simp;omega,by rw [outcome];simp;omega,?_⟩
  intro i l
  exact ⟨by simpa only [w,Bool.false_eq_true,if_false] using switchedB true (raised x k-1) _ _ l,
    by simpa only [opposite,w,Bool.not_false,if_true] using switchedB false (raised x k-1) _ _ l⟩

theorem rescue (x : Nat) (h : 0<x) :
    Halts CTS.next CTS.halted (bit true x x) ∧ ¬Halts CTS.next CTS.halted (bit false x x) := by
  rw [outcome,outcome]
  simp
  omega

end Rule30.DoubleRelay.Bobbin.Cross
