import Rule30.BobbinRelayRailTwentyThreeParallelFieldWords

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Single raw positions give the sum and carry bits. The four possible
totals also have distinct marker prefixes even where one bit of
the answer coincides.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

theorem pack (w r : List Bool) (s : Tape) :
    prefixTape (w++r) s=prefixTape w (prefixTape r s) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,prefixTape,ih]

theorem count (w r : List Bool) : width (w++r)=width w+width r := by
  induction w with
  | nil => simp [width]
  | cons b w ih => simp [width,ih,Nat.add_assoc]

variable {x s : Tape} {n : Nat} {c a b : Bool} {u : Trace} {q : Carry}

theorem extract (h : Mark x (n+1) u) (i : Nat) (e : u[i]?=some q) :
    steps x i n=q.bit := by
  induction i generalizing x u with
  | zero =>
    cases u with
    | nil => simp at e
    | cons p u =>
      have f := (future_cons.mp h.future).1
      have g : p=q := by simpa using e
      rw [←g,←f]
      exact (congrFun (RingScan.recover x) n).symm
  | succ i ih =>
    cases u with
    | nil => simp at e
    | cons p u =>
      rw [show i+1=1+i by omega,steps_add]
      exact ih (x:=push x) (u:=u) ⟨(future_cons.mp h.future).2⟩ (by simpa using e)

theorem stored (h : Mark x (n+1) (register c)) : steps x 6 n=c := by
  cases c
  · exact extract h 6 (q:=cold) rfl
  · exact extract h 6 (q:=hot) rfl

theorem measure (h : Mark x (n+1) (total (c.toNat+a.toNat+b.toNat))) :
    steps x 3 n=sum c a b := by
  let k := c.toNat+a.toNat+b.toNat
  have t : ∃ q, (total k)[3]?=some q ∧ q.bit=sum c a b := by
    cases c <;> cases a <;> cases b
    · exact ⟨cold,rfl,rfl⟩
    · exact ⟨hot,rfl,rfl⟩
    · exact ⟨hot,rfl,rfl⟩
    · exact ⟨warm,rfl,rfl⟩
    · exact ⟨hot,rfl,rfl⟩
    · exact ⟨warm,rfl,rfl⟩
    · exact ⟨warm,rfl,rfl⟩
    · exact ⟨hot,rfl,rfl⟩
  obtain ⟨q,u,e⟩ := t
  exact (extract h _ u).trans e

theorem sumAt (hn : 2≤n) (h : Mark x n (register c))
    (d : drop x n=prefixTape (record a b) s) (z : Stable s) :
    Mark (steps x 348) (n+508) (total (c.toNat+a.toNat+b.toNat)) ∧
    steps x 351 (n+507)=sum c a b := by
  rw [record,pack] at d
  have a1 := Works.follow (readFirst c a) (readSecond c a b) hn h d (prepend _ z)
  obtain ⟨y,_⟩ := a1.1
  rw [count,(spans a b).1,(spans a b).2.1] at y
  exact ⟨y,by rw [show 351=348+3 by decide,steps_add];exact measure (n:=n+507) y⟩

theorem stage (hn : 2≤n) (h : Mark x n (register c))
    (d : drop x n=prefixTape (record a b) s) (z : Stable s) :
    steps x 351 (n+507)=sum c a b ∧
    Mark (steps x 444) (n+660) (register (Parallel.carry c a b)) ∧
    drop (steps x 444) (n+660)=s := by
  have g := advance c a b hn h d z
  rw [(spans a b).2.2.2] at g
  exact ⟨(sumAt hn h d z).2,g.1⟩

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
