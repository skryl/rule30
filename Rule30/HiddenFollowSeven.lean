import Rule30.TagRelaySixteenPass

/-! Adapt TagRelay.Sixteen.Ending to a known finite prefix and a set of seven-bit
endings. Every further cell to the east can be arbitrary. -/
namespace Rule30.HiddenFollow.Phase.Seven
open Ruler (frame)

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open Plan.Packed (join update pack pack_lt pack_bit ones ones_bit)
open Rule30.Packet (Has agree evolve)

def ending (x : Row) (n : Nat) : Fin 128 :=
  ⟨Plan.Packed.pack (fun i => x (↑n+↑i)) 7,pack_lt _ _⟩
def piece (n a v : Nat) := Plan.Packed.update 1 (join 1 2 (a >>> (n-2)) v)

structure Prefix (x : Row) (n a m : Nat) : Prop where
  fixed : Has x 0 n a
  openEnd : m.testBit (ending x n).val=true

def spread (k v : Nat) :=
  (if k=0 then 0x1 else
    if k=1 then 0x10000000000000001 else
    if k=2 then 0x1000000010000000100000001 else
    if k=3 then 0x10001000100010001000100010001 else
    if k=4 then 0x1010101010101010101010101010101 else
    if k=5 then 0x11111111111111111111111111111111 else
    if k=6 then 0x55555555555555555555555555555555 else
    0xffffffffffffffffffffffffffffffff) <<< (v &&& ones (7-k))

def covers (m k v : Nat) := (m &&& spread k v) == spread k v

private theorem cover {m k v : Nat} (l : k≤7) (g : covers m k v=true)
    (b : Fin 128) (a : agree (7-k) v b.val=true) : m.testBit b.val=true := by
  have table : ∀r : Fin 8,∀j : Fin 128,(spread r.val j.val).testBit j.val=true := by decide +kernel
  have e : (spread k v).testBit b.val=true := by
    rw [agree,beq_iff_eq] at a
    rw [spread,a]
    exact table ⟨k,by omega⟩ b
  have h := congrArg (fun z : Nat => z.testBit b.val) (beq_iff_eq.mp g)
  simpa [Nat.testBit_and,e] using h

def pass (n a m k u : Nat) :=
  decide (2≤n ∧ k≤7 ∧ ∀v : Fin 128,m.testBit v.val=true →
    agree k (piece n a v.val) (Plan.Packed.update 1 a >>> (n-2))=true ∧
    covers u k (piece n a v.val >>> k)=true)

variable {x : Row} {n a m u k v w : Nat}

theorem begin (h : Has x 0 n a) : Prefix x n a 340282366920938463463374607431768211455 :=
  ⟨h,(by decide : ∀ i : Fin 128,(340282366920938463463374607431768211455:Nat).testBit i.val=true) (ending x n)⟩

theorem ending.has (x : Row) (n : Nat) : Has x n 7 (ending x n).val := by
  intro i h
  dsimp only [ending]
  simp [pack_bit,h]

theorem Prefix.tip (h : Prefix x n a m) (l : 2≤n) :
    Has (frame x 1) (↑(n-2:Nat)) 7 (piece n a (ending x n).val) := by
  have z : Has x (↑(n-2:Nat)) 2 (a >>> (n-2)) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h.fixed _ (by omega)]
    congr 1;omega
  have b : Has x (↑(n-2:Nat)+↑(2:Nat)) 7 (ending x n).val := by
    rw [show (↑(n-2:Nat):Int)+↑(2:Nat)=↑n by omega]
    exact ending.has x n
  have e := (z.append b).after (m:=7) 1 (by decide)
  intro i hi
  rw [frame,show (↑(n-2:Nat):Int)+↑i+↑(1:Nat)=↑(n-2:Nat)+↑(1:Nat)+↑i by omega]
  exact e _ hi

private theorem bit (h : agree n a v=true) (l : k<n) : a.testBit k=v.testBit k := by
  have e := congrArg (fun b : Nat => b.testBit k) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,l] using e

theorem Prefix.step (h : Prefix x n a m) (g : pass n a m k u=true) :
    Prefix (frame x 1) (n-2+k) (Plan.Packed.update 1 a) u := by
  rw [pass,decide_eq_true_eq] at g
  obtain ⟨l,b,p⟩ := g
  obtain ⟨j,z⟩ := p _ h.openEnd
  have d := h.tip l
  constructor
  · intro i hi
    by_cases r : i<n-2
    · rw [frame,show (0:Int)+↑i+↑(1:Nat)=0+↑(1:Nat)+↑i by omega]
      exact h.fixed.after (m:=n-2) 1 (by omega) i r
    have e := bit (k:=i-(n-2)) j (by omega)
    rw [Nat.testBit_shiftRight,show n-2+(i-(n-2))=i by omega,d _ (by omega),
      show (↑(n-2:Nat):Int)+↑(i-(n-2))=0+↑i by omega] at e
    exact e.symm
  apply cover b z
  rw [agree,beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,ones_bit]
  by_cases r : i<7-k
  · rw [Nat.testBit_shiftRight,d _ (by omega),ending.has _ _ _ (by omega),
      show (↑(n-2:Nat):Int)+↑(k+i)=↑(n-2+k:Nat)+↑i by omega]
  simp [r]

end Rule30.HiddenFollow.Phase.Seven
