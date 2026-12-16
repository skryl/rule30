import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetter

/-! A generated second high shifts the global cyclic-tag phase. It drains all remaining data, while the all-neutral input loops for ever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter
open HiddenTile.Ivy.Fifo (Word)
open Penta.Heddle (block move)
open Penta.Veil (issue earlier_live)
variable {n i j k : Nat} {w v : Word}

theorem idle (l : i<n) : input n i false=pad n := by
  change pad i++pad (n-i-1+1)=pad n
  rw [together,show i+(n-i-1+1)=n by omega]

theorem forever (n j : Nat) : tape (pad n) (3*j)=pad n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases n with
    | zero =>
      rw [show 3*(j+1)=3*j+1+1+1 by omega,tape]
      simp only [HiddenTile.Ivy.Fifo.tick,show HiddenTile.Ivy.Fifo.line mail (pad 0)
        (3*j)=[] from ih]
      rfl
    | succ n =>
      have m := write (v:=pad n) false ih
      rw [m]
      exact move neutral n

theorem infinite (l : i<n) : ¬halts (input n i false) := by
  rw [idle l]
  rintro ⟨k,e⟩
  have q : tape (pad n) (3*(k+1))≠[] := by
    rw [forever]
    intro z
    have f := countPad n
    rw [z,List.length_nil] at f
    omega
  exact earlier_live _ _ _ q k (by omega) e

def zeros (n : Nat) := block [false] n

/-- Once a generated 110 reaches the head it adds one extra zero
after the usual 100. -/
theorem shift (l : i<n) :
    tape (input n i true) (3*(n+i+1))=pad n++[false] := by
  have q := three (a:=true) (b:=true) (c:=false) (receipt l true)
  simp only [post,issue,even,middle,last] at q
  rw [show 3*(n+i+1)=3*(n+i)+3 by omega,q]
  rw [show pad n=pad (n-1)++neutral by
    rw [pad,pad,move,show n-1+1=n by omega]]
  simp [List.append_assoc]

/-- On the shifted pass the initial high of each 100 emits just
one zero. None of the generated zeros will write anything. -/
theorem shifted (m r : Nat) (h : tape w (3*r+1)=pad m++v) :
    tape w (3*(r+m)+1)=v++zeros m := by
  induction m generalizing r v with
  | zero => rw [Nat.add_zero r,h];simp [pad,zeros,block]
  | succ m ih =>
    change tape w (3*r+1)=(neutral++pad m)++v at h
    rw [List.append_assoc] at h
    have t := three (a:=true) (b:=false) (c:=false) h
    simp only [post,issue,if_pos rfl,if_neg (by decide : false≠true),middle] at t
    have g : tape w (3*(r+1)+1)=pad m++(v++[false]) := by
      rw [show 3*(r+1)+1=3*r+1+3 by omega,t,List.append_assoc]
      simp
    have a := ih (r+1) g
    rw [show r+1+m=r+(m+1) by omega,List.append_assoc] at a
    exact a

theorem finalPass (l : i<n) :
    tape (input n i true) (9*n+3*i+4)=zeros n := by
  have h := rotate n (n+i+1) (shift l)
  have s := one (a:=false) (v:=pad n) h
  change _=pad n++[] at s
  rw [List.append_nil] at s
  have q := shifted (v:=[]) n (n+i+1+n) (by rw [List.append_nil];exact s)
  rw [show 3*(n+i+1+n+n)+1=9*n+3*i+4 by omega,List.nil_append] at q
  exact q

theorem erase (h : tape w k=zeros n) (a : j≤n) : tape w (k+j)=zeros (n-j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have g := ih (by omega)
    rw [show n-j=n-(j+1)+1 by omega] at g
    have m := one (a:=false) (v:=zeros (n-(j+1))) g
    change _=zeros (n-(j+1))++[] at m
    rw [List.append_nil] at m
    exact m

theorem drains (l : i<n) :
    tape (input n i true) (10*n+3*i+4)=[] ∧
    ∀j<10*n+3*i+4,tape (input n i true) j≠[] := by
  have a := erase (j:=n) (finalPass l) (by omega)
  rw [Nat.sub_self,show 9*n+3*i+4+n=10*n+3*i+4 by omega] at a
  have b := erase (j:=n-1) (finalPass l) (by omega)
  rw [show n-(n-1)=1 by omega] at b
  have c : tape (input n i true) (9*n+3*i+4+(n-1))≠[] := by rw [b];decide
  refine ⟨a,?_⟩
  intro j e
  rcases Nat.eq_or_lt_of_le (show j≤9*n+3*i+4+(n-1) by omega) with rfl|s
  · exact c
  exact earlier_live _ _ _ c j s

theorem exact (l : i<n) (b : Bool) : halts (input n i b) ↔ b=true := by
  cases b
  · exact iff_of_false (infinite l) (by decide)
  exact iff_of_true ⟨_,(drains l).1⟩ rfl

end Letter

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
