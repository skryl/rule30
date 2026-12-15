import Rule30.HiddenTileHollyBridgeSource

/-! The two startup digits are data. Only the older blocks
enter the controller. Each arbitrary bit chooses one table.
The same three cyclic tables take over after the original tape. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Ivy.Fifo (Word)
open Queue (input)

def pins (a b : Bool) := [true,a,b]
def boot (a b : Bool) := Direct.encode (input (pins a b))
def reverse (a b : Bool) := codeValue [false,b,a]
def packedPair (a b : Bool) := codeValue [false,a,!b]
def crossed (a b d : Bool) := codeValue [d && a && !b,b,a]
def start : Map := fun i => [0,2,1,3,0,0,3,0][i.val]!
def keep : Map := fun i => [1,3,0,2,0,0,0,0][i.val]!
def use : Map := fun i => [4,6,0,7,0,0,0,0][i.val]!
def hold (d : Bool) : Map := fun i =>
  (if d then [5,0,0,0,0,0,2,3] else [1,4,6,7,0,0,2,3])[(arrive (label i)).val]!
def scrub : Map := fun i => [0,1,2,3,0,1,2,3][i.val]!
def choose (ds : Word) (j : Nat) := if j<ds.length then keep else use
def digit (ds : Word) (j : Nat) := ds[j]?.getD false
def feed (ds : Word) : Feed := fun k =>
  if k=0 then start else if k=1 then choose ds 0 else if k<drain ds then
    let j := (k-2)/3
    if k=date j then hold (digit ds j)
    else if k=date j+1 then scrub else choose ds (j+1)
  else Queue.feed program k
def reg (a b : Bool) (ds : Word) := state (feed ds) 0 (boot a b)

variable {a b d : Bool} {ds : Word} {j k : Nat}

theorem cyclic (ds : Word) : Repeats (feed ds) (drain ds) 3 := by
  refine ⟨by decide,fun k h => ?_⟩
  have l : 2≤k := by unfold drain date at h;omega
  rw [feed,feed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact (Queue.cyclic program).2 k (by omega)

theorem high (h : j<ds.length) :
    feed ds (date j)=hold (digit ds j) ∧
    feed ds (date j+1)=scrub ∧
    feed ds (date j+2)=choose ds (j+1) := by
  have u : date j+2<drain ds := by unfold drain date;omega
  have v : 2≤date j := by unfold date;omega
  have p (b : Nat) (l : b<3) : (date j+b-2)/3=j := by unfold date;omega
  simp only [feed,if_neg (by omega : date j≠0),if_neg (by omega : date j≠1),
    if_neg (by omega : date j+1≠0),if_neg (by omega : date j+1≠1),
    if_neg (by omega : date j+2≠0),if_neg (by omega : date j+2≠1),
    if_pos (by omega : date j<drain ds),if_pos (by omega : date j+1<drain ds),
    if_pos u,show (date j-2)/3=j from p 0 (by decide),p 1 (by decide),p 2 (by decide)]
  simp

theorem low (ds : Word) (k : Nat) : feed ds (drain ds+k)=Queue.feed program (drain ds+k) := by
  have l : 2≤drain ds := by unfold drain date;omega
  rw [feed,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem firstPair (a b : Bool) (ds : Word) : reg a b ds 1=reverse a b := by
  change start (boot a b)=reverse a b
  decide +revert

theorem nextStep (a b : Bool) (ds : Word) (k : Nat) :
    reg a b ds (k+1)=feed ds k (reg a b ds k) := by
  rw [reg,state,Nat.zero_add]

theorem cross (a b : Bool) (h : j<ds.length)
    (e : reg a b ds (date j)=packedPair a b) :
    reg a b ds (date j+1)=crossed a b (digit ds j) ∧
    reg a b ds (date j+2)=reverse a b ∧
    reg a b ds (date (j+1))=choose ds (j+1) (reverse a b) := by
  have y := high h
  have q : reg a b ds (date j+1)=crossed a b (digit ds j) := by
    rw [nextStep,e,y.1]
    exact (by decide +kernel : ∀a b d : Bool,hold d (packedPair a b)=crossed a b d) _ _ _
  have u : reg a b ds (date j+2)=reverse a b := by
    rw [nextStep,y.2.1,q]
    exact (by decide : ∀a b d : Bool,scrub (crossed a b d)=reverse a b) _ _ _
  refine ⟨q,u,?_⟩
  rw [show date (j+1)=date j+2+1 by unfold date;omega,nextStep,y.2.2,u]

theorem phasePair (a b : Bool) (h : j≤ds.length) :
    reg a b ds (date j)=choose ds j (reverse a b) := by
  induction j with
  | zero =>
    change reg a b ds (1+1)=_
    rw [nextStep,firstPair]
    rfl
  | succ j ih =>
    have q := ih (by omega)
    rw [choose,if_pos (by omega)] at q
    rw [(by decide : ∀a b : Bool,keep (reverse a b)=packedPair a b) a b] at q
    exact (cross a b (by omega) q).2.2

theorem stored (a b : Bool) (h : j<ds.length) :
    reg a b ds (date j)=packedPair a b := by
  rw [phasePair a b (Nat.le_of_lt h),choose,if_pos h]
  decide +revert

theorem active (a b : Bool) (h : k<drain ds) : reg a b ds k≠4 := by
  by_cases z : k=0
  · rw [z]
    change boot a b≠4
    decide +revert
  by_cases one : k=1
  · rw [one,firstPair]
    decide +revert
  let j := (k-2)/3
  have u : j<ds.length := by unfold j;unfold drain date at h;omega
  have g := stored a b u
  have q := cross a b u g
  rcases (show k=date j ∨ k=date j+1 ∨ k=date j+2 by unfold date j;omega) with r|r|r
  · rw [r,g]
    exact (by decide : ∀a b : Bool,packedPair a b≠4) _ _
  · rw [r,q.1]
    exact (by decide : ∀a b d : Bool,crossed a b d≠4) _ _ _
  rw [r,q.2.1]
  exact (by decide : ∀a b : Bool,reverse a b≠4) _ _

theorem outputAt (a b : Bool) (ds : Word) (k : Nat) :
    reg a b ds (drain ds+k)=output a b k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,drain,phasePair a b (Nat.le_refl _),choose,if_neg (by omega)]
    decide +revert
  | succ k ih =>
    rw [←Nat.add_assoc,nextStep,ih,low,Queue.feed,drain,rule,advance,Queue.tape.round]

theorem marked (a b : Bool) (ds : Word) (k : Nat) :
    reg a b ds k=4 ↔ source a b ds k=[] := by
  by_cases l : k<drain ds
  · simp [active a b l,unspent a b l]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show drain ds≤k by omega)
  rw [outputAt,empty,stop]

end Rule30.HiddenTile.Holly.Home.Bridge
