import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkRun

/-!
Command 8 has a pure 67-cell western period. A finite program
preceded by k copies of this command begins with exactly 9k cells
of that period. Indices here increase towards the west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def stock (j : Nat) := (0x21eaf74d6763a96ab : Nat).testBit (j%67)
def head := patch eight 4
def piece (k : Nat) := pack (fun i => stock (k+16-i)) 16

theorem span (k : Nat) :
    (insert (piece k) (stock (k+8))).testBit 0=stock (k+17) := by
  have p : ∀j : Fin 67, (insert (piece j.val) (stock (j.val+8))).testBit 0=
      stock (j.val+17) := by decide +kernel
  have e (i : Nat) : stock (k+i)=stock (k%67+i) := by
    rw [stock,stock,show (k+i)%67=(k%67+i)%67 by omega]
  have h : piece k=piece (k%67) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [piece,piece,pack_bit,pack_bit]
    by_cases a : i<16
    · rw [show k+16-i=k+(16-i) by omega,
        show k%67+16-i=k%67+(16-i) by omega,e]
    rw [decide_eq_false a,Bool.false_and,Bool.false_and]
  rw [h,e 8,e 17]
  exact p ⟨k%67,by omega⟩

theorem fixed (j : Nat) : pull head stock j=stock j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j<17
    · have h : ∀i : Fin 17,pull head stock i.val=stock i.val := by decide +kernel
      exact h ⟨j,l⟩
    obtain ⟨k,rfl⟩ : ∃k,j=k+17 := ⟨j-17,by omega⟩
    have e (i : Nat) (li : i<16) :
        (trail head stock k).testBit i=(piece k).testBit i := by
      rw [piece,pack_bit,decide_eq_true li,Bool.true_and,trailBit _ _ _ _ (by omega),
        ih _ (by omega)]
    rw [pull,if_neg (by omega),show k+17-16=k+1 by omega,trail,←span k]
    simp only [insert,Nat.testBit_xor,Nat.testBit_shiftLeft,Loop.shadow e]
    rfl

def delay (n : Nat) (ds : List Op) := List.replicate n eight ++ ds
def row (n : Nat) (ds : List Op) := profile (delay n ds)

theorem next (n : Nat) (ds : List Op) :
    delay (n+1) ds=eight::delay n ds := by rw [delay,List.replicate_succ,List.cons_append];rfl

theorem later (n : Nat) (ds : List Op) (hn : 1≤n) :
    row (n+1) ds=pull head (row n ds) := by
  rw [row,next,profile,row]
  obtain ⟨m,rfl⟩ : ∃m,n=m+1 := ⟨n-1,by omega⟩
  rw [next]
  rfl

theorem regular (ds : List Op) (n j : Nat) (hj : j<9*n) :
    row n ds j=stock j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases l : n=0
    · subst n
      have b : j<9 := by omega
      have h : ∀(m : Fin 6) (i : Fin 9),
          (patch eight m).testBit (16-i.val)=stock i.val := by decide +kernel
      rw [row,next,profile,pull,if_pos (by omega)]
      exact h _ ⟨j,b⟩
    rw [later _ _ (by omega),←fixed j]
    by_cases a : j<17
    · rw [pull,pull,if_pos a,if_pos a]
    rw [pull,pull,if_neg a,if_neg a,Loop.trailEq (r:=stock) _ _ (fun i h => ih _ (by omega))]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
