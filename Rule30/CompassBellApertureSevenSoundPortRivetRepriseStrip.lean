import Rule30.CompassBellApertureSevenSoundPortRivetRepriseCopy

/-! Follow four exact moving half-rows. The western field is
common through tick 916. A short comparison locates the first
intact Canal station on each trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def endWord := Ray.walk patch 916
def afterCut (t u i : Nat) := Ray.walk (Ray.walk patch t ^^^ 2^(2199+i)) u
def call (n t i : Nat) := Pin.change (seed n) (root n+↑i+↑t) t

def place (n k : Nat) := wall n+2132-41*↑k
def span (k : Nat) := 2132-41*k

structure Ends (n : Nat) (x : Row) (z : Nat) : Prop where
  lower : Lower x (wall n) 8
  top : Top x (wall n+1) z

variable (n : Nat)

theorem ends : Ends n (run (seed n) 916) endWord := by
  have a := Fork.advance (surface n) 916
  rw [show low n+↑(916:Nat)=wall n+1 by unfold low;omega] at a
  exact ⟨landed n,a⟩

theorem cone (t j u : Nat) (h : u≤916) (i : Int) (l : i≤wall n) :
    call n t j u i=run (seed n) u i := by
  unfold call Pin.change
  by_cases d : u<t
  · rw [if_pos d]
  rw [if_neg d]
  conv => rhs; rw [show u=t+(u-t) by omega,run_add]
  apply light_cone
  intro p _ g
  rw [Sentry.flip,Tower.trial,if_neg (by unfold root low;omega)]

theorem editedEnd {t u : Nat} (h : t+u=916) (i : Nat) :
    Ends n (call n t i 916) (afterCut t u i) := by
  constructor
  · intro j
    rw [cone _ _ _ _ (by omega) _ (by omega),landed]
  have p := Fork.switch (Fork.advance (surface n) t) (2199+i)
  rw [show low n+↑t+↑(2199+i:Nat)=root n+↑i+↑t by unfold root;omega] at p
  have a := Fork.advance p u
  rw [show low n+↑t+↑u=wall n+1 by unfold low;omega] at a
  rw [call,Pin.change,if_neg (by omega),show 916-t=u by omega]
  exact a

set_option maxRecDepth 2500 in
private theorem table :
    (plate >>> 533)%2^1599=plate%2^1599 ∧
    ∀i : Fin 533,plate.testBit i.val=ground 8 (2131-i.val) := by decide +kernel

set_option exponentiation.threshold 4000 in
private theorem reference (m : Nat) (h : m<2132) :
    plate.testBit m=ground 8 (2131-m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases g : m<533
    · exact table.2 ⟨m,g⟩
    have f := congrArg (fun u=>Nat.testBit u (m-533)) table.1
    dsimp only at f
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : m-533<1599),Bool.true_and,Bool.true_and,
      Nat.testBit_shiftRight,show 533+(m-533)=m by omega,ih (m-533) (by omega) (by omega),
      ←Canal.period 8 (2131-(m-533)),show (2131-(m-533))%533=(2131-m)%533 by omega,Canal.period] at f
    exact f

variable {n : Nat} {x : Row} {z k : Nat}

theorem Ends.cut (a : Ends n x z) (l : k≤52) (e : z%2^span k=plate%2^span k) :
    x=lay (place n k) (8+k) (z >>> span k) := by
  let y := lay (wall n+2132) 8 0
  have v : Lower y (place n k) (8+k) := Fork.westward (Canal.lower (wall n+2132) 8 0) k
  have w : Lower y (wall n) 8 := by
    have p : Lower y (place n 52) (8+52) := Fork.westward (Canal.lower (wall n+2132) 8 0) 52
    rw [show place n 52=wall n by unfold place;omega] at p
    exact p.phase (by decide)
  funext i
  by_cases h : i≤place n k
  · have r : y i=lay (place n k) (8+k) (z >>> span k) i := by
      rw [show i=place n k-↑(place n k-i).toNat by omega,v,Canal.lower]
    rw [←r]
    by_cases g : i≤wall n
    · rw [show i=wall n-↑(wall n-i).toNat by omega,a.lower,w]
    obtain ⟨m,u⟩ : ∃m : Nat,i=wall n+1+↑m := ⟨(i-wall n-1).toNat,by omega⟩
    have b : m<span k := by unfold span;unfold place at h;omega
    have q := congrArg (fun r=>Nat.testBit r m) e
    dsimp only at q
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true b,
      Bool.true_and,Bool.true_and] at q
    have t := reference m (by unfold span at b;omega)
    have f : y i=ground 8 (2131-m) := by
      rw [show i=wall n+2132-↑(2131-m:Nat) by unfold span at b;omega]
      exact Canal.lower _ _ _ _
    rw [f,u,a.top,q,t]
  obtain ⟨m,u⟩ : ∃m : Nat,i=place n k+1+↑m := ⟨(i-place n k-1).toNat,by omega⟩
  rw [u,upper,show place n k+1=wall n+1+↑(span k) by unfold place span;omega,a.top.higher]

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
