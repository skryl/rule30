import Rule30.BobbinLogicReturnCyclerRelayHeadSmall

/-! Cut the startup guard down to the longest uninterrupted run of
phase-one highs. Only two concrete startups need to be measured for
a fixed k. The detector uses the head bit on consecutive commands and
the ordinary phase of the last one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Reel (ticks)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 15000

def lead : Tape → Nat
  | [] => 0
  | d::t => if d=1 then lead t+1 else 0

def peak : Tape → Nat
  | [] => 0
  | d::t => max (lead (d::t)) (peak t)

theorem dominates (u v : Tape) (d : Nat) : d ≤ peak (u++ticks 1 d++v) := by
  induction u with
  | nil =>
    have z (m : Nat) : m≤lead (ticks 1 m++v) := by
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        change m+1≤lead (1::(ticks 1 m++v))
        rw [lead,if_pos rfl];omega
    cases d with
    | zero => exact Nat.zero_le _
    | succ m => exact Nat.le_trans (z (m+1)) (Nat.le_max_left _ _)
  | cons a u ih =>
    rw [List.cons_append,List.cons_append,peak]
    exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem keeps {x u v : Tape} {d : Nat}
    (l : x.Sublist (u++ticks 1 d++v))
    (e : x.count 1=(u++ticks 1 d++v).count 1) :
    d≤peak x := by
  obtain ⟨y,z,rfl,g,q⟩ := List.sublist_append_iff.mp l
  obtain ⟨w,a,rfl,k,c⟩ := List.sublist_append_iff.mp g
  have h := k.count_le 1
  have j := q.count_le 1
  have t : a.count 1≤a.length := List.count_le_length
  rw [List.count_append,List.count_append,List.count_append,
      List.count_append,(copies d).2.2] at e
  have s := c.eq_of_length_le (by rw [Reel.ticks_size];omega)
  subst a
  exact dominates _ _ _

def bound (k : Nat) (b : Bool) := peak (book k (least k b) 0)
def threshold (k : Nat) := max (bound k false) (bound k true)+1

def Window (d : Nat) (w : Word) (s : Nat) :=
  log w s (5*d)=ticks 1 d ∧ Four w (s+5*d)

variable {k n : Nat} {b : Bool}

theorem later (h : Hits k n b) {m s d : Nat} (l : bound k b<d)
    (a : Window d (seed k n m) s) :
    stamp (seed k n m) (launch k) < s+5*d := by
  let w := seed k n m
  by_cases z : stamp w (launch k)<s+5*d
  · exact z
  obtain ⟨r,u⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  have v : book k n m=log w 0 s++ticks 1 d++log w (s+5*d) r := by
    change log w 0 (stamp w (launch k))=_
    rw [u,logJoin,logJoin w 0 s,Nat.zero_add,Nat.zero_add,a.1]
  obtain ⟨p,q⟩ := reduced h m
  rw [v] at p q
  exact (Nat.not_le_of_lt l (keeps p q)).elim

theorem past (h : Hits k n b) {m s : Nat}
    (a : Window (threshold k) (seed k n m) s) :
    stamp (seed k n m) (launch k)<s+5*threshold k := by
  apply later h _ a
  unfold threshold
  cases b <;> omega

theorem windows (h : Hits k n true) (m d N : Nat) :
    ∃s,N≤s ∧ Window d (seed k n m) s := by
  obtain ⟨s,l,q,v,g⟩ := sourcePrefix h m d N
  obtain ⟨_,c,r,o⟩ := span q g
  have j0 := logPrefix g
  rw [(copies d).1,q,(copies d).2.1] at j0
  refine ⟨s,l,j0,c,?_⟩
  rw [o]
  rfl

theorem alarm (h : Hits k n b) (m : Nat) :
    (∃s,Window (threshold k) (seed k n m) s) ↔ b=true := by
  constructor
  · rintro ⟨t,g⟩
    cases b
    · exact (noFour h m _ (Nat.le_of_lt (past h g)) g.2).elim
    · rfl
  · intro g
    subst b
    obtain ⟨s,_,v⟩ := windows h m (threshold k) 0
    exact ⟨s,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
