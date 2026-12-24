import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchWake

/-! Packed prefix propagation with no assumption at the eastern end.
A high final known cell admits one further output. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (Agree ray)
open Plan.Packed (join join_left join_right bit update update_bit pack pack_bit pack_lt ones ones_bit)
open Commands (Op)

structure Block where
  width : Nat
  word : Nat
  deriving Repr, DecidableEq

def Exact (x : Row) (b : Block) :=
  ∀k : Nat,k<b.width → x (↑k+1)=b.word.testBit k

def pin (u : Op) := u.1.toNat+2*u.2.toNat

def joinPair (b : Block) (u : Op) := join 1 2 (pin u) b.word

def push (b : Block) (u : Op) : Block :=
  let z := joinPair b u
  ⟨if z.testBit (b.width+1) then b.width+1 else b.width,update 1 z⟩

private theorem attached {x : Row} {b : Block} {u : Op} (g : Exact x b)
    (e : head x=u) (k : Nat) (l : k<b.width+2) :
    x (↑k-1)=(joinPair b u).testBit k := by
  by_cases a : k<2
  · have v := join_left (L:=1) (j:=0) (x:=pin u) (y:=b.word) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at v
    rw [joinPair,v]
    obtain ⟨c,d⟩ := u
    rw [head,Prod.mk.injEq] at e
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact e.1.trans (by cases c <;> cases d <;> rfl)
    exact e.2.trans (by cases c <;> cases d <;> rfl)
  have v := join_right (L:=1) (i:=k) (n:=2) (j:=0) (x:=pin u) (y:=b.word)
    (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at v
  rw [joinPair,v,show (↑k:Int)-1=↑(k-2:Nat)+1 by omega]
  exact g _ (by omega)

theorem carried {x : Row} {b : Block} {u : Op} (g : Exact x b)
    (e : head x=u) : Exact (ray x 1) (push b u) := by
  intro k h
  let z := joinPair b u
  have h1 : k≤b.width := by unfold push at h;dsimp only at h;split at h <;> omega
  have f := update_bit (L:=1) (i:=k) (j:=0) z
  simp only [bit,Nat.one_mul,Nat.add_zero] at f
  change ray x 1 (↑k+1)=(update 1 z).testBit k
  rw [Carrier.advance,show ray x 0=x by funext j;simp [ray,Rule30.run],
    show (↑k:Int)+1-2=↑k-1 by omega,show (↑k:Int)+1-1=↑(k+1:Nat)-1 by omega,
    attached g e k (by omega),attached g e (k+1) (by omega),f]
  by_cases a : k<b.width
  · rw [show (↑k:Int)+1=↑(k+2:Nat)-1 by omega,attached g e (k+2) (by omega)]
  have v : z.testBit (k+1)=true := by
    change k<(if z.testBit (b.width+1) then b.width+1 else b.width) at h
    rw [show k=b.width by omega] at h ⊢
    split at h
    · assumption
    omega
  unfold z at v ⊢
  rw [localRule,localRule,v,Bool.true_or,Bool.true_or]

def drop (b : Block) : Block := ⟨b.width-2,b.word >>> 2⟩

theorem dropped {x : Row} {b : Block} (g : Exact x b) :
    Exact (shift x 2) (drop b) := by
  intro k h
  change k<b.width-2 at h
  change shift x 2 (↑k+1)=(b.word >>> 2).testBit k
  rw [Nat.testBit_shiftRight,shift,show (2:Int)+(↑k+1)=↑(2+k:Nat)+1 by omega]
  exact g _ (by omega)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
