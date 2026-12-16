import Rule30.DoubleRelayBobbinTrackSwitchbackJumpGate

/-! A listener can join on any two consecutive marks. Their spacing
alone identifies both announced pins. The truth-table answer at
the first pin controls the second pin and the next executed opcode. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def First (d : Bool) (x : Row) (t : Nat) :=
  mark d x t ∧ ∀k,k<t → ¬mark d x k

def Next (d : Bool) (x : Row) (t u : Nat) :=
  t<u ∧ mark d x u ∧ ∀k,t<k → k<u → ¬mark d x k

def Promise (w : Program) (j : Nat) (x : Row) (t : Nat) (b : Bool) :=
  Open w j (run x (t+lead b)) b ∧ ∀d k,t<k → k<t+lead b → ¬mark d x k

def tap (x : Row) (t : Nat) (b : Bool) := run x (t+lead b) (site b)

variable {w : Program} {j t u : Nat} {d v r : Bool}

theorem first (a : Open w j x b) (d : Bool) :
    First d x (announced b (choice w j x b)) := by
  have e := (timing b (choice w j x b)).2.2.1
  exact ⟨(heard a d e).mpr rfl,fun _ h g=>Nat.ne_of_lt h ((heard a d (by omega)).mp g)⟩

theorem firstPromise (a : Open w j x b) :
    Promise w (advance j (choice w j x b)) x (announced b (choice w j x b))
      (choice w j x b) := by
  unfold Promise
  rw [(timing ..).1]
  exact ⟨again a,fun d _ h l g=>Nat.ne_of_gt h ((heard a d l).mp g)⟩

theorem Promise.shift {s : Nat} (h : Promise w j (run x s) t b) :
    Promise w j x (s+t) b := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_assoc,run_add];exact h.1
  intro d k l q
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show s≤k by omega)
  rw [mark,Beacon.Long.shift]
  exact h.2 d _ (by omega) (by omega)

theorem promise (a : Open w j x b) (h : mark d x t) :
    ∃i r,Promise w i x t r := by
  induction t using Nat.strongRecOn generalizing x j b with
  | ind t ih =>
    by_cases l : t<interval b (choice w j x b)
    · rw [(heard a d l).mp h]
      exact ⟨_,_,firstPromise a⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [mark,Beacon.Long.shift] at h
    have := timing b (choice w j x b)
    obtain ⟨k,r,g⟩ := ih i (by omega) (again a) h
    exact ⟨k,r,g.shift⟩

theorem Promise.follow (h : Promise w j x t b) (d : Bool) :
    let r := eval (w j) b (tap x t b)
    Next d x t (t+gap b r) ∧ Promise w (advance j r) x (t+gap b r) r := by
  intro r
  have p := first h.1 d
  have q := firstPromise h.1
  have z : t+gap b r=t+lead b+announced b (choice w j (run x (t+lead b)) b) :=
    (Nat.add_assoc ..).symm
  rw [z]
  refine ⟨⟨?_,?_,?_⟩,q.shift⟩
  · have := timing b (choice w j (run x (t+lead b)) b);omega
  · rw [mark,Beacon.Long.shift]
    exact p.1
  intro k l e
  by_cases a : k<t+lead b
  · exact h.2 d k l a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [mark,Beacon.Long.shift]
  exact p.2 i (by omega)

theorem Next.unique (p : Next d x t u) (h : Next d x t n) : u=n := by
  by_cases l : u<n
  · exact False.elim (h.2.2 u p.1 l p.2.1)
  by_cases l : n<u
  · exact False.elim (p.2.2 n h.1 l h.2.1)
  omega

theorem listener (a : Open w j x b) (h : mark d x t) (p : Next d x t u) :
    ∃v r,u=t+gap v r ∧ ∃i,
      Promise w i x t v ∧ r=eval (w i) v (tap x t v) ∧
      Promise w (advance i r) x u r := by
  obtain ⟨i,v,g⟩ := promise a h
  obtain ⟨q,z⟩ := g.follow d
  have l := p.unique q
  exact ⟨v,_,l,i,g,rfl,l.symm ▸ z⟩

def decode (n : Nat) : Bool × Bool := (decide (77000≤n),decide (n=59440 ∨ n=91740))

theorem gap_code (b r : Bool) : decode (gap b r)=(b,r) := by decide +revert

theorem joinAt (a : Open w j x b) (h : mark d x t) (p : Next d x t u) :
    let (v,r) := decode (u-t)
    ∃i,Open w i (run x (t+lead v)) v ∧ r=eval (w i) v (tap x t v) ∧
      Open w (advance i r) (run x (u+lead r)) r := by
  obtain ⟨v,r,e,i,g,z,q⟩ := listener a h p
  rw [e,Nat.add_sub_cancel_left,gap_code]
  exact ⟨i,g.1,z,e ▸ q.1⟩

theorem recurring (a : Open w j x b) (d : Bool) (n : Nat) :
    ∃t u,n≤t ∧ mark d x t ∧ Next d x t u := by
  induction n with
  | zero =>
    obtain ⟨p,_⟩ := (firstPromise a).follow d
    exact ⟨_,_,Nat.zero_le _,(first a d).1,p⟩
  | succ n ih =>
    obtain ⟨t,u,l,h,p⟩ := ih
    obtain ⟨i,r,g⟩ := promise a p.2.1
    obtain ⟨s,_⟩ := g.follow d
    exact ⟨u,_,by have := p.1;omega,p.2.1,s⟩

end Rule30.TrackChime.Switchback.Fork.Jump
