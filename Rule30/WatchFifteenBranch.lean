import Rule30.WatchFifteenGate

/-!
From tick 27 to the common clock edge. The computed bit controls
how many blocks are consumed. It can leave an arbitrarily long
prefix of complete blocks or remove them all.
-/
namespace Rule30.Watched.Control.Fifteen.Gate

open Store

def rounds (k : Nat) := 4*k+13
def keep (k : Nat) := (3*k+10)/7
def row (k x : Nat) (v : Bool) := pack k (head x v)
def endWord (k x : Nat) (v : Bool) := go (rounds k) (row k x v)
def Leftover (k : Nat) (f : Bool) (y : Nat) :=
  if f then Fast y else ∃ z,y=pack (keep k) z

variable {x k : Nat} {a b v f : Bool}

private theorem keep_bounds (l : 3≤k) :
    2≤keep k ∧ keep k≤k := by unfold keep;omega

theorem Leftover.read (h : Leftover k f x) (l : 3≤k) : Receiver x f := by
  cases f
  · obtain ⟨z,rfl⟩ := h
    have b := (keep_bounds l).1
    rw [show keep k=2+(keep k-2) by omega,combine]
    exact ⟨_,rfl⟩
  exact h

private theorem more {i : Phase} {r : Nat} (h : Word i x)
    (l : 3≤k) (n : r+2*(mark i).toNat≤7*(k-keep k)) :
    safe r (pack k x)=true ∧ Leftover k false (go r (pack k x)) := by
  have b : r≤turns i (k-keep k) := by
    have z : (mark i).toNat≤1 := by cases mark i <;> decide
    unfold turns;omega
  have a := (h.drain (k-keep k) 0).2.1
  rw [Nat.zero_add,show turns i (k-keep k)=r+(turns i (k-keep k)-r) by omega,
    (together _ _ _).1,Bool.and_eq_true] at a
  obtain ⟨p,q⟩ := through a.1 (keep k)
  rw [←combine,Nat.add_sub_of_le (keep_bounds l).2] at p q
  exact ⟨p,_,q⟩

private theorem advance_branch (h : Branch v f x) (l : 3≤k) :
    safe (rounds k-steps v f) (pack k x)=true ∧
    Leftover k f (go (rounds k-steps v f) (pack k x)) := by
  cases f
  · apply more (i:=mode v) h l
    unfold rounds steps keep
    cases v
    · rw [show mark (mode false)=true by decide,show Bool.toNat true=1 by decide];simp;omega
    rw [show mark (mode true)=false by decide,show Bool.toNat false=0 by decide];simp;omega
  obtain ⟨p,q,r⟩ := Fast.drain h k 0
  rw [Nat.zero_add] at p q
  rw [show rounds k-steps v true=4*k by simp [rounds,steps],q,pack]
  exact ⟨p,r⟩

theorem Data.depart (h : Data x a b) (v : Bool) (l : 3≤k) :
    safe (rounds k) (row k x v)=true ∧ Leftover k ((a && b) ^^ v) (endWord k x v) := by
  let f := (a && b) ^^ v
  obtain ⟨_,_,p,q⟩ := h.run v
  obtain ⟨u,z⟩ := through p k
  have j : steps v f≤rounds k := by
    unfold steps rounds
    cases v <;> cases f <;> simp <;> omega
  rw [endWord,row,show rounds k=steps v f+(rounds k-steps v f) by omega,(together _ _ _).1,
    (together _ _ _).2,u,z,Bool.true_and]
  exact advance_branch q l

theorem Data.begin (h : Data x a b) (k : Nat) :
    safe 3 (pack (k+4) x)=true ∧
    go 3 (pack (k+4) x)=pack (k+3) (token x) ∧ (token x).testBit 7=(a && b) := by
  obtain ⟨p,q,_⟩ := h.run false
  obtain ⟨a,b⟩ := shifted p (k+3)
  exact ⟨a,b,q⟩

theorem Data.control (h : Data x a b) (v : Bool) (l : 3≤k) :
    let s := seed (k+4) x
    let z := Rule30.run s 27
    let u := if v then Watched.flip z (site (k+3) 7) else z
    s (site (k+4) 1)=a ∧ s (site (k+4) 2)=b ∧
    z (site (k+3) 7)=(a && b) ∧
    Gap u (36*(k+4)-27) (state 0 (endWord k x v)) ∧
    Leftover k (u (site (k+3) 7)) (endWord k x v) := by
  obtain ⟨p,q,r⟩ := h.begin k
  have t : Rule30.run (seed (k+4) x) 27=seed (k+3) (token x) := by
    have a := (follow p).eq
    rw [q] at a
    exact a
  have j : (if v then Watched.flip (seed (k+3) (token x)) (site (k+3) 7)
      else seed (k+3) (token x))=seed (k+3) (edit v (token x)) := by
    cases v
    · rfl
    exact toggle _ _ _ _
  have f : (edit v (token x)).testBit 7=((a && b) ^^ v) := by
    cases v
    · simp [edit,r]
    rw [edit,if_pos rfl,Nat.testBit_xor,r];rfl
  obtain ⟨c,d⟩ := h.depart v l
  have g := follow c
  rw [show 9*rounds k=36*(k+4)-27 by unfold rounds;omega] at g
  dsimp only
  rw [t,j,read,read,read,read,r,f,seed,combine]
  exact ⟨h.bits.1,h.bits.2,rfl,g,d⟩

end Rule30.Watched.Control.Fifteen.Gate
