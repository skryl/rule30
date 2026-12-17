import Rule30.TrackQuorumPursuitConflict

/-! Convert conflict-mask positions to facts on the physical row
without assuming a particular site choice. -/
namespace Rule30.TrackQuorum.Pursuit.Conflict
open Header (reference)
open Scan
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Packet (m v k : Nat) :=
  ∀i : Nat,m.testBit i=true → run reference (k+1) i=v.testBit i

def Centered (y : Row) := ∀t : Nat,t<11385 → ∀i : Nat,i<4 →
  run y t ((i:Int)-1)=run reference (t+1) i

variable {m v k t x f : Nat} {y : Row}

theorem insert (a : RowAt (t+1) x) (e : ((x >>> (t+1)) &&& m)=v) : Packet m v t := by
  intro i l
  rw [←e,Nat.testBit_and,l,Bool.and_true,Nat.testBit_shiftRight,a,cell,
    if_pos (by omega),show ((i:Int)+↑(t+1)).toNat=t+1+i by omega]

theorem recorded (n : Nat) (r : RowAt (t+1) x)
    (h : (gather m v n t x f).testBit k=true) :
    f.testBit k=true ∨ 64≤k ∧ k<t+n ∧ Packet m v k := by
  induction n generalizing t x f with
  | zero => exact .inl h
  | succ n ih =>
    rw [gather] at h
    rcases ih r.next h with q|⟨l,j,a⟩
    · split at q
      · rename_i c
        rw [Nat.testBit_or,Bool.or_eq_true] at q
        rcases q with p|p
        · exact .inl p
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at p
        subst_vars
        have d := of_decide_eq_true p
        rw [←d]
        exact .inr ⟨c.1,by omega,insert r c.2⟩
      exact .inl q
    exact .inr ⟨l,by omega,a⟩

theorem physical (P w : Word) (h : 11400≤Header.width P) :
    Centered ((Queue.code (Track.Shape.table P)).row w) := by
  intro t a i l
  have q := Header.common P w t ((i:Int)-1) (by omega) (by omega)
  rw [Int.sub_add_cancel] at q
  exact q

theorem chosen {n : Nat} (u : Centered y) (l₀ : n≤11385)
    (a : (gather m v n 0 (act start) 0).testBit k=true) :
    64≤k ∧ k<11385 ∧ ∀i : Nat,i<4 → m.testBit i=true → run y k ((i:Int)-1)=v.testBit i := by
  rcases recorded n origin.next a with h|⟨l,b,p⟩
  · simp at h
  rw [Nat.zero_add] at b
  have e := Nat.lt_of_lt_of_le b l₀
  exact ⟨l,e,fun i c d => (u k e i c).trans (p i d)⟩

theorem both {n p u v : Nat} (a : survey n u v=true) (l : 2≤p) (h : p≤n+1) :
    conflict u v p≠0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [survey,Bool.and_eq_true,decide_eq_true_eq] at a
    by_cases b : p=n+2
    · rw [b];exact a.1
    exact ih a.2 (by omega)

theorem split {p west east : Nat} (a : conflict west east p≠0) :
    ∃k,(west.testBit k=true ∧ east.testBit (k+p)=true) ∨
       (east.testBit k=true ∧ west.testBit (k+p)=true) := by
  obtain ⟨k,b⟩ := Record.bit a
  rw [conflict,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.add_comm p,
    Bool.and_eq_true,Bool.and_eq_true] at b
  exact ⟨k,b.elim (fun q => .inr q.symm) (fun q => .inl q.symm)⟩

theorem obstacle (p : Nat) (l : 2≤p) (h : p≤10000) :
    ∃k,(west.testBit k=true ∧ east.testBit (k+p)=true) ∨
       (east.testBit k=true ∧ west.testBit (k+p)=true) :=
  split (both checked l h)

end Rule30.TrackQuorum.Pursuit.Conflict
