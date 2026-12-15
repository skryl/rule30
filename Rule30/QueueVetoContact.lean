import Rule30.WatchHeadCanalSafe

/-!
At a phase-eleven contact, no assumption on the eastern continuation
is needed for the next fourteen readings seven sites to the west.
A high rightmost bit protects its own update from the unknown neighbor.
-/
namespace Rule30.QueueVeto.Contact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

variable {x : Row} {b : Int} {a t : Nat}

private def slice (z : Nat × Nat) : Nat × Nat :=
  (z.1-(if z.2.testBit (z.1-1) then 1 else 2),
    z.2 ^^^ ((z.2 >>> 1) ||| (z.2 >>> 2)))

private theorem advance {z : Nat × Nat} (h : Has x b z.1 z.2) :
    Has (step x) (b+1) (slice z).1 (slice z).2 := by
  intro i l
  have e : i+1<z.1 := by
    dsimp [slice] at l;split at l <;> omega
  simp only [slice,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,step,
    localRule,show 1+i=i+1 by omega,show 2+i=i+2 by omega,
    show b+↑(i+1:Nat)-1=b+↑i by omega,show b+1+↑i=b+↑(i+1:Nat) by omega,
    show b+↑(i+1:Nat)+1=b+↑(i+2:Nat) by omega,←h i (by omega),←h (i+1) e]
  by_cases f : i+2<z.1
  · rw [h (i+2) f]
  have u : z.2.testBit (z.1-1)=true := by
    dsimp [slice] at l
    split at l
    · assumption
    omega
  rw [show i+1=z.1-1 by omega,u]
  simp

private def strip : Nat → Nat × Nat
  | 0 => (23,0x568746)
  | i+1 => slice (strip i)

private theorem follows (h : Lower x b 11) (d : x (b+1)=true) (i : Nat) :
    Has (run x i) (b-21+↑i) (strip i).1 (strip i).2 := by
  induction i with
  | zero =>
    have bits : ∀ i : Fin 22, (0x568746:Nat).testBit i.val=ground 11 (21-i.val) :=
      by decide +kernel
    intro i l
    change i<23 at l
    change (0x568746:Nat).testBit i=x (b-21+↑(0:Nat)+↑i)
    by_cases k : i<22
    · rw [show b-21+↑(0:Nat)+↑i=b-↑(21-i:Nat) by omega,h]
      exact bits ⟨i,k⟩
    rw [show b-21+↑(0:Nat)+↑i=b+1 by omega,d,show i=22 by omega]
    decide
  | succ i ih =>
    rw [run,strip,show b-21+↑(i+1:Nat)=b-21+↑i+1 by omega]
    exact advance ih

theorem readings (h : Lower x b 11) (d : x (b+1)=true) (i : Nat) (l : i≤14) :
    run x i (b-7)=(0x15b6:Nat).testBit i := by
  have table : ∀ k : Fin 15, 14-k.val<(strip k.val).1 ∧
      (strip k.val).2.testBit (14-k.val)=(0x15b6:Nat).testBit k.val :=
    by decide +kernel
  obtain ⟨f,g⟩ := table ⟨i,by omega⟩
  rw [←g,follows h d i _ f]
  congr 1;dsimp only;omega

theorem tip (h : Lower x b 11) (d : x (b+1)=true) (i : Nat) (l : i≤2) :
    run x i b=false := by
  have table : ∀ k : Fin 3, 21-k.val<(strip k.val).1 ∧
      (strip k.val).2.testBit (21-k.val)=false := by decide +kernel
  obtain ⟨f,g⟩ := table ⟨i,by omega⟩
  rw [follows h d i _ f] at g
  rwa [show b-21+↑i+↑(21-(⟨i,by omega⟩ : Fin 3).val:Nat)=b by dsimp only;omega] at g


/-- The west four cells, the station, and the single high contact. -/
private def seed (p : Nat) :=
  32+(ground p 4).toNat+2*(ground p 3).toNat+4*(ground p 2).toNat+
    8*(ground p 1).toNat+16*(ground p 0).toNat

private def short (p : Nat) : Nat → Nat × Nat
  | 0 => (6,seed p)
  | i+1 => slice (short p i)

private theorem localStrip (h : Lower x b a) (d : x (b+1)=true) (i : Nat) :
    Has (run x i) (b-4+↑i) (short (a%13) i).1 (short (a%13) i).2 := by
  induction i with
  | zero =>
    have bits : ∀ p : Fin 13, ∀ j : Fin 5,
        (seed p.val).testBit j.val=ground p.val (4-j.val) := by decide +kernel
    intro j l
    change j<6 at l
    change (seed (a%13)).testBit j=x (b-4+↑(0:Nat)+↑j)
    by_cases k : j<5
    · rw [show b-4+↑(0:Nat)+↑j=b-↑(4-j:Nat) by omega,h.phase (Nat.mod_mod a 13).symm]
      exact bits ⟨a%13,by omega⟩ ⟨j,k⟩
    rw [show b-4+↑(0:Nat)+↑j=b+1 by omega,d,show j=5 by omega]
    exact (by decide +kernel : ∀ p : Fin 13, (seed p.val).testBit 5=true) ⟨a%13,by omega⟩
  | succ i ih =>
    rw [run,short,show b-4+↑(i+1:Nat)=b-4+↑i+1 by omega]
    exact advance ih

def word (p : Nat) :=
  if p=0 then 12 else if p=5 then 4 else if p=10 then 10 else 16

/-- The first five vertical readings are entirely forced at any first
contact phase. Bits are in chronological order from the low bit. -/
theorem five (h : Lower x b a) (f : hit x b) (j : Fin 5) :
    run x j.val b=(word (a%13) : Nat).testBit j.val := by
  have table : ∀ p : Fin 13, clock p.val=false → ∀ i : Fin 5,
      4-i.val<(short p.val i.val).1 ∧
      (short p.val i.val).2.testBit (4-i.val)=(word p.val).testBit i.val := by decide +kernel
  have l : clock (a%13)=false := by
    simpa only [clock,Nat.mod_mod] using h.current.symm.trans f.1
  obtain ⟨q,r⟩ := table ⟨a%13,by omega⟩ l j
  rw [←r,localStrip h f.2 j.val _ q]
  congr 1;omega

end Rule30.QueueVeto.Contact
