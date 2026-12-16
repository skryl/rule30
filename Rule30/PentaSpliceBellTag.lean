import Rule30.PentaSpliceBellInstall
import Rule30.CompassQueueFlareVerdict

/-! A family of cyclic tag systems for complete Splice programs.
The source uses one complementary register pair per operation.
Its final pair either drains the tape or enters a fixed word cycle. -/
namespace Rule30.Penta.Splice.Bell.Tag
open Rotor.Front.Pair.Compass.Queue.Flare
open CTS (Config initial halted)
set_option Elab.async false
variable {u v : Program} {k r : Nat} {d : Bool}

def pair (d : Bool) := [d,!d]
def last (u : Program) := 2*u.length+1
def repeatWord (r : Nat) := List.replicate r false++[true]

def program (u : Program) : CTS.Program where
  size := last u+1
  positive := Nat.zero_lt_succ _
  rules i :=
    if h : i.val/2<u.length then
      let z := u[i.val/2]
      pair (op z.1 z.2 (decide (i.val%2=0)))
    else if i.val=last u then repeatWord (last u) else []

def cfg (u : Program) (k : Nat) (w : List Bool) : Config (program u) :=
  ⟨⟨k%(last u+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩,w⟩
def stage (u : Program) (k : Nat) (d : Bool) := cfg u (2*k) (pair d)
def retry (u : Program) (r : Nat) := cfg u (last u-r) (repeatWord r)

theorem start (u : Program) (d : Bool) : stage u 0 d=initial (program u) (pair d) := by
  unfold stage cfg initial
  congr 1

theorem tick (h : k≤last u) (b : Bool) (w : List Bool) :
    CTS.next (cfg u k (b::w))=cfg u (k+1)
      (if b then w++(program u).rules ⟨k,Nat.lt_succ_of_le h⟩ else w) := by
  rw [cfg,CTS.next]
  simp only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]
  rfl

theorem rule (h : k<u.length) (j : Nat) (l : j<2) :
    (program u).rules ⟨2*k+j,by show 2*k+j<last u+1;unfold last;omega⟩=
      pair (op u[k].1 u[k].2 (decide (j=0))) := by
  simp only [program]
  rw [dif_pos (by omega)]
  dsimp
  simp [show (2*k+j)/2=k by omega,show (2*k+j)%2=j by omega]

theorem tail0 (u : Program) :
    (program u).rules ⟨2*u.length,by show 2*u.length<last u+1;unfold last;omega⟩=[] := by
  simp only [program]
  rw [dif_neg (by omega),if_neg (by unfold last;omega)]

theorem tail1 (u : Program) :
    (program u).rules ⟨last u,Nat.lt_succ_self _⟩=repeatWord (last u) := by
  simp only [program]
  rw [dif_neg (by unfold last;omega),if_pos (by simp)]

theorem pairStep (h : k<u.length) (d : Bool) :
    CTS.next (CTS.next (stage u k d))=stage u (k+1) (op u[k].1 u[k].2 d) := by
  have a : 2*k≤last u := by unfold last;omega
  have b : 2*k+1≤last u := by unfold last;omega
  rw [stage,pair,tick a]
  cases d
  · rw [if_neg (by decide),tick b,rule h 1 (by decide)]
    rw [stage,show 2*(k+1)=2*k+1+1 by omega]
    rfl
  have g := rule h 0 (by decide)
  simp only [Nat.add_zero] at g
  rw [if_pos rfl,g,List.singleton_append,tick b]
  rw [stage,show 2*(k+1)=2*k+1+1 by omega]
  rfl

theorem endStep (u : Program) (d : Bool) :
    CTS.next (CTS.next (stage u u.length d))=
      if d then cfg u 0 [] else retry u (last u) := by
  rw [stage,pair,tick (by unfold last;omega),tail0,List.append_nil,ite_self,
    tick (by unfold last;omega)]
  change cfg u (last u+1) (if !d then []++(program u).rules ⟨last u,Nat.lt_succ_self _⟩ else [])=_
  rw [tail1]
  cases d <;> simp [cfg,retry]

theorem retryStep (h : r+1≤last u) :
    CTS.next (retry u (r+1))=retry u r := by
  rw [retry,repeatWord,List.replicate_succ,List.cons_append,tick (by omega),
    if_neg (by decide),show last u-(r+1)+1=last u-r by omega]
  rfl

theorem retryEnd (u : Program) : CTS.next (retry u 0)=retry u (last u) := by
  change CTS.next (cfg u (last u) [true])=_
  rw [tick (Nat.le_refl _),tail1]
  simp [cfg,retry]

theorem head (u : Program) (k : Nat) (d : Bool) :
    (stage u k d).tape.head?=some d ∧
    (CTS.next (stage u k d)).tape.head?=some (!d) := by
  cases d <;> exact ⟨rfl,rfl⟩

end Rule30.Penta.Splice.Bell.Tag
