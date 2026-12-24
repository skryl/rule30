import Rule30.CouplerStripeSelectBankVoteTrackReport

/-! A count of flags is not needed to run the local
observer. Their simultaneous number on the unmodified seed has
no fixed bound, even though each flag occupies one cell. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {m k t : Nat} {a : Bool} {i : Int}

theorem shift {s : Nat} (c : Clock (Depth.base true) s) (m : Nat) :
    Clock (Depth.base true) (Rise.pulse m+s) := by
  obtain ⟨n,l,y⟩ := (exactClock Pivot.original _).mp c
  exact (exactClock Pivot.original _).mpr
    ⟨2^m+n,by have z : 0<2^m := Nat.pow_pos (by decide);omega,by rw [y,pulseEq,index,index,index,Nat.mul_add]⟩

theorem copy (h : Rise.At m k a) (l : t<k) (f : Flag (Depth.base true) t i) :
    Flag (Depth.base true) (Rise.pulse m+t) (↑(Rise.pulse m)+i) := by
  obtain ⟨s,u,rfl,rfl,c,b⟩ := fromFlag f
  rw [←Nat.add_assoc,show (↑(Rise.pulse m):Int)+(↑s-↑u)=↑(Rise.pulse m+s:Nat)-↑u by omega]
  apply toFlag
  refine ⟨shift c m,?_⟩
  intro v p
  have y := Depth.nearSpot k a
  have e := (Depth.prefixCycle h.2).later s
  have z (i : Int) (g : 0≤i) :
      Carrier.ray (right (Depth.base true) (Rise.pulse m+s)) v i=
        Carrier.ray (right (Depth.base true) s) v i := by
    have d := e.after v (i-2*↑v) (by omega)
    rw [Switch.Register.west,Switch.Register.west,Int.sub_add_cancel] at d
    exact d
  rw [Depth.waiting,z _ (by decide),z _ (by decide)]
  exact b _ p

theorem west (f : Flag (Depth.base true) t i) : -↑t<i := by
  obtain ⟨s,u,rfl,rfl,c,_⟩ := fromFlag f
  have := c.1
  omega

def Many (t n : Nat) := ∃p : Nat → Int,
  (∀i : Nat,i<n → Flag (Depth.base true) t (p i)) ∧
  ∀i j : Nat,i<j → j<n → p j<p i

theorem more {n : Nat} (v : Many t n) : ∃w,Many w (n+1) := by
  obtain ⟨m,k,a,_,_,l,h,_⟩ := Rise.large t
  obtain ⟨p,y,b⟩ := v
  let r := Rise.pulse m
  have g := (Rise.lifted h (Rise.original k 0)).scan
  have q := (alive Pivot.original (atTime Pivot.original m) (k:=t) g).mpr (Nat.le_of_lt l)
  refine ⟨r+t,fun i => if i<n then ↑r+p i else ↑r-↑t,?_,?_⟩
  · intro i _
    dsimp only
    split
    · rename_i e
      exact copy h l (y i e)
    exact toFlag q
  intro i j u d
  dsimp only
  rw [if_pos (show i<n by omega)]
  by_cases e : j<n
  · rw [if_pos e];have := b _ _ u e;omega
  rw [if_neg e]
  have := west (y i (by omega))
  omega

theorem unbounded (n : Nat) : ∃t,Many t n := by
  induction n with
  | zero => exact ⟨0,fun _ => 0,by intro _ v;omega,by intro _ _ _ v;omega⟩
  | succ n ih =>
    obtain ⟨t,e⟩ := ih
    exact more e

end Rule30.WriteChain.Select.Bank.Vote.Track
