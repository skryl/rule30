import Rule30.Period20MemoryTable

/-! The two finite checks lift to infinitely many returns on the original unmodified Rule 30 line, with arbitrary data farther west. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {long b go y : Bool}

theorem Loaded.pack (h : Loaded x b go long.toNat) :
    Fits x long.toNat (loadedWord long b go (x 18)) := by
  intro i l
  have e := layout long b go (x 18) ⟨i,l⟩
  dsimp only at e ⊢
  rw [e]
  split
  next q => rw [q];rfl
  exact h _ (by omega)

theorem unpack (g : Wind x long.toNat 0) (q : Fits x long.toNat (loadedWord long b go y)) :
    Loaded x b go long.toNat ∧ x 18=y := by
  constructor
  · intro j l
    by_cases a : j≤pos long.toNat
    · have v : (j-18).toNat<width long.toNat := by unfold pos at a;unfold width;omega
      have e := (q (j-18).toNat v).trans (layout long b go y ⟨_,v⟩)
      dsimp only at e
      rwa [show 18+↑(j-18).toNat=j by omega,if_neg (by omega : (j-18).toNat≠0)] at e
    rw [g j (by omega),(installation b go long.toNat j).2 (by omega)]
  have v : 0<width long.toNat := by unfold width;omega
  exact (q 0 v).trans ((layout long b go y ⟨0,v⟩).trans (if_pos rfl))

theorem Loaded.back (h : Loaded x b go long.toNat) :
    Loaded (frame x (spacing long)) (stored long b go) go long.toNat ∧
    frame x (spacing long) 18=target long b go (x 18) := by
  have u := h.sweep h.pack (spacing long)
  rw [execute] at u
  apply unpack _ u
  intro j l
  rw [h.wind (spacing long) j l]
  unfold east
  rw [show (j-27-2*↑(spacing long))%5=(j-27-2*↑(0:Nat))%5 by
    cases long <;> dsimp [spacing] <;> omega]

def visit (long : Bool) (n : Nat) := n*spacing long

def storeAt (long b go : Bool) (n : Nat) :=
  if n%2=0 then b else stored long b go
def targetAt (long b go y : Bool) (n : Nat) :=
  if n%2=0 then y else target long b go y

theorem twice : ∀l a c d : Bool,
    stored l (stored l a c) c=a ∧ target l (stored l a c) c (target l a c d)=d := by decide

theorem Loaded.visits (h : Loaded x b go long.toNat) (n : Nat) :
    Loaded (frame x (visit long n)) (storeAt long b go n) go long.toNat ∧
    frame x (visit long n) 18=targetAt long b go (x 18) n := by
  induction n with
  | zero => simp only [visit,Nat.zero_mul,Ruler.origin];exact ⟨h,rfl⟩
  | succ n ih =>
    rw [visit,Nat.succ_mul,←visit,Ruler.add]
    obtain ⟨p,q⟩ := ih.1.back
    rw [ih.2] at q
    by_cases e : n%2=0
    · simp only [storeAt,targetAt,if_pos e,if_neg (by omega : ¬(n+1)%2=0)] at p q ⊢
      exact ⟨p,q⟩
    simp only [storeAt,targetAt,if_neg e,if_pos (by omega : (n+1)%2=0)] at p q ⊢
    rw [(twice long b go (x 18)).1] at p
    rw [(twice long b go (x 18)).2] at q
    exact ⟨p,q⟩

/-- Each return starts a fresh first response. Other words can follow that response. -/
theorem Loaded.readAgain (h : Loaded x b go long.toNat) (n t : Nat) (i : Fin 4) :
    First (frame x (visit long n)) t i ↔ go=true ∧
      t=15*long.toNat+5 ∧ i=answer (storeAt long b go n) long.toNat :=
  (h.visits n).1.reply t i

/-- A physical cell reads the previously updated storage bit five ticks into each short visit. -/
theorem Loaded.sample (h : Loaded x b true false.toNat) (n : Nat) :
    frame x (visit false n+5) 19=storeAt false b true n := by
  have u := (h.readAgain n 5 (answer (storeAt false b true n) 0)).2 ⟨rfl,rfl,rfl⟩
  rw [Ruler.add,(ports u.1).1]
  cases storeAt false b true n <;> decide

end Rule30.Period20.Memory
