import Rule30.BobbinGuardThree

/-! Replay directly on samples of the physical Rule 30 orbit. All
strobe positions below are relative to the same host clock. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (age elapsed parse Move)
open Queue.Fast (shape raw)
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (speed)
open Fifo.Lace (Pairs same)
open Fifo.Lace.Return (input board row)
set_option Elab.async false
set_option maxRecDepth 12000

def Play (u : Pairs) (n : Nat) : Nat → Nat → Prop
  | 0,m => m=n
  | i+1,m => ∃ z d,Play u n i z ∧ Move (clock u) (shape source) (sample u z) d ∧ m=z+d

def Reads (u : Pairs) (k n : Nat) (v : Word) :=
  ∀ r y,parse (clock u) (raw source).length (sample u n) r y=true ↔ k=r ∧ y=v

def Finished (u : Pairs) (m : Nat) := ¬∃ d,Move (clock u) (shape source) (sample u m) d

def During (u : Pairs) (j n : Nat) :=
  Board.commandAt (input u) j<date u n ∧ date u n<Board.commandAt (input u) (j+1)

variable {u : Pairs} {j k n m q i t N : Nat} {v : Word}

theorem play (u : Pairs) (n i m : Nat) :
    Play u n i m ↔ Walk (clock u) source n i m := by
  induction i generalizing m with
  | zero => exact Iff.rfl
  | succ i ih => simp only [Play,Walk,observed,ih]

theorem prefixAt (a : Play u n t m) (l : i≤t) :
    ∃ q,n≤q ∧ q≤m ∧ Play u n i q := by
  induction t generalizing i m with
  | zero =>
    rw [Play] at a
    subst m
    exact ⟨n,Nat.le_refl _,Nat.le_refl _,by rw [show i=0 by omega];rfl⟩
  | succ t ih =>
    obtain ⟨z,d,r,h,rfl⟩ := a
    by_cases e : i=t+1
    · obtain ⟨q,x,y,_⟩ := ih r (Nat.le_refl _)
      subst i
      exact ⟨_,by omega,Nat.le_refl (z+d),z,d,r,h,rfl⟩
    obtain ⟨q,x,y,b⟩ := ih r (show i≤t by omega)
    exact ⟨q,x,by omega,b⟩

theorem during (l : elapsed source (input u) j<n) (h : n<elapsed source (input u) (j+1)) :
    During u j n :=
  ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left l _) speed,
   Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h _) speed⟩

theorem silence (g : ¬same u) (a : During u j n) (i : Nat) :
    date u n≠Board.commandAt (input u) i ∧ ¬Watched.alarm.fires (run (row u) i) := by
  refine ⟨?_,(Fifo.Lace.Return.quietGrowth u g i).1⟩
  obtain ⟨l,h⟩ := a
  rcases Nat.lt_trichotomy i j with b|rfl|b
  · have := (board u).orderedAt (lives g _) b
    omega
  · omega
  by_cases e : i=j+1
  · rw [e];omega
  have := (board u).orderedAt (lives g i) (show j+1<i by omega)
  omega

theorem replay (h : Insert (clock u) source (input u) j k n v) (p : k%5=0) :
    (∀ i m,Play u n i m ↔ Queue.Flare.Focus.Path.live source v i ∧
      (clock u).E+m=2^k*age i (line source v i)) ∧
    (∀ i m,Play u n i m → Reads u (k+i) m (line source v i)) ∧
    (∀ i m,Play u n i m → (Finished u m ↔ line source v i=[])) := by
  have a := origin h p
  refine ⟨fun i m => (play ..).trans (scaled (table u) a),?_,?_⟩
  · intro i m l
    rw [Reads,observed]
    exact command (table u) a ((play ..).mp l)
  intro i m l
  have e := (track (table u) a ((play ..).mp l))
  have f := (Queue.Binary.transition _ (table u) (s:=Queue.Flare.Focus.Path.state
    source v i) (n:=m) ⟨_,e⟩).1
  rw [Finished,observed,f]
  exact Classical.not_not

theorem finalRun (a : Complete u j k n v t m) :
    Play u n t m ∧ Finished u m ∧
      ∀ i≤t,∃ q,Play u n i q ∧ During u j q ∧ Reads u (k+i) q (line source v i) := by
  obtain ⟨b,p,w,e,h⟩ := a
  obtain ⟨_,r,f⟩ := replay b p
  have y := (play ..).mpr w
  refine ⟨y,(f _ _ y).mpr e,?_⟩
  intro i l
  obtain ⟨q,x,z,s⟩ := prefixAt y l
  exact ⟨q,s,during (Nat.lt_of_lt_of_le b.1 x) (Nat.lt_of_le_of_lt z h),r _ _ s⟩

theorem longRun (g : ¬same u) (N : Nat) :
    ∃ j k n m,N<j ∧ Window u j ∧
      Complete u j k n (three N) (5*N+17) m ∧
      Play u n (5*N+17) m ∧ Finished u m ∧
      ∀ i≤5*N+17,∃ q,Play u n i q ∧ During u j q ∧
        Reads u (k+i) q (line source (three N) i) := by
  obtain ⟨j,y,r,h⟩ := growth g (5*N+14)
  obtain ⟨k,n,m,a⟩ := triple g h (N:=N) (by rw [(highEnd N).1];omega)
  rw [(highEnd N).1] at a
  exact ⟨j,k,n,m,by omega,h,a,finalRun a⟩

end Rule30.ForwardLoom.Bobbin.Guard
