import Rule30.CopperCodaStation

/-! Carillon on finite prefixes. A silent three-cycle follows the last decision, providing all future ranks to the separate moving Queue. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Carillon (pair result translated mark store hit listen date)
open Carillon.Token

variable (s : Stream) (n : Nat) (e : Row)

def deck : Schedule := fun i => if i<n+1 then Carillon.act i (s i) else spin

theorem before (i : Nat) (h : i≤n+1) : runAt (deck s n) i=store s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [runAt,deck,if_pos (by omega),ih (by omega),store]

theorem after (i : Nat) (h : n+1≤i) :
    runAt (deck s n) (i+1)=spin (runAt (deck s n) i) := by
  rw [runAt,deck,if_neg (by omega)]

def wheel : Wheel where
  s := deck s n
  n := n+1
  b := 1
  pos := by decide
  cyclic j h := by rw [deck,deck,if_neg (by omega),if_neg (by omega)]
  shift i := by rw [Nat.one_mul,Nat.one_mul,←Nat.add_assoc,after _ _ _ (by omega)]

theorem lamp (t : Nat) : watch (start (deck s n) e) t ↔
    ∃k,t=moment k ∧ store s (k+1)=hot ∧ k<n+1 := by
  rw [lampAt]
  apply exists_congr
  intro k
  by_cases u : k<n+1
  · rw [before _ _ _ (by omega),and_iff_left u]
  rw [after _ _ _ (by omega)]
  have b (r : Token) : spin r ≠ hot := by cases r <;> decide
  simp [b,u]

theorem pairAt (t : Nat) : listen (start (deck s n) e) t ↔
    listen (Carillon.start s e) t ∧ t<moment n := by
  rw [Carillon.listen,lamp,lamp,Carillon.twiceAt]
  constructor
  · rintro ⟨⟨k,rfl,a,u⟩,m,h,b,l⟩
    have v : m=k+1 := by unfold moment period at h;omega
    subst m
    exact ⟨⟨k,rfl,a,b⟩,by unfold moment period;omega⟩
  rintro ⟨⟨k,rfl,a,b⟩,h⟩
  have v : k<n := by unfold moment period at h;omega
  exact ⟨⟨k,rfl,a,by omega⟩,k+1,by unfold moment period;omega,b,by omega⟩

theorem resultAt (t : Nat) : listen (start (deck s n) e) t ↔
    ∃j,hit s j ∧ j+20<n ∧ t=date j := by
  rw [pairAt,Carillon.exact]
  constructor
  · rintro ⟨⟨j,h,rfl⟩,l⟩
    exact ⟨j,h,by unfold Carillon.date moment period at l;omega,rfl⟩
  rintro ⟨j,h,u,rfl⟩
  exact ⟨⟨j,h,rfl⟩,by unfold Carillon.date moment period;omega⟩

def mounted (p : CTS.Program) (w : Word) := (wheel s n).installOn p w

theorem heard (p : CTS.Program) (w : Word) (t : Nat) :
    listen (mounted s n p w).row t ↔ ∃j,hit s j ∧ j+20<n ∧ t=date j :=
  resultAt s n _ t

end Rule30.Copper.Coda
