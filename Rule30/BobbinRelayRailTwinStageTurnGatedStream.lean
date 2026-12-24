import Rule30.BobbinRelayRailTwinStageTurnGatedRead

/-!
Every legal prefix on one fixed command stream. One predetermined cell
per instruction distinguishes the first illegal debit. No later sample
in a failed run is used.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

abbrev Program := Nat → Code

def stock (f : Program) (j : Nat) : Tape := fun k =>
  block (f (j+k/1958)) (fun _ => false) (k%1958)

theorem inside (q : Code) (s t : Tape) (k : Nat) (hk : k<1958) :
    block q s k=block q t k := by
  simp only [block,partWord,Rec.concat,if_pos (show k-266-713-266<713 by omega)]

theorem after (q : Code) (s : Tape) (k : Nat) : block q s (1958+k)=s k := by
  unfold block partWord
  rw [Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega),
    show 1958+k-266-713-266-713=k by omega]

theorem expose (f : Program) (j : Nat) :
    stock f j=block (f j) (stock f (j+1)) := by
  funext k
  by_cases h : k<1958
  · rw [stock,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_zero]
    exact inside _ _ _ k h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1958≤k by omega)
  rw [after,stock,stock,show j+(1958+k)/1958=j+1+k/1958 by omega,
    show (1958+k)%1958=k%1958 by omega]

def stateAt (a : Value) (f : Program) : Nat → Value
  | 0 => a
  | j+1 => (stateAt a f j).next (f j)

def Legal (a : Value) (f : Program) (j : Nat) :=
  ∀k<j, (stateAt a f k).enabled (f k)

def Placed (x : Tape) (n : Nat) (a : Value) (f : Program) :=
  2≤n ∧ Primed x n pulse (15*a.i) (lead a.b) ∧ drop x n=stock f 0

def probe (x : Tape) (n j : Nat) := steps x (1365*j+1350) (n+1958*j+1957)

variable {x : Tape} {n j : Nat} {a : Value} {f : Program}

namespace Placed

theorem loop (p : Placed x n a f) (l : Legal a f j) :
    Primed x (n+1958*j) pulse (15*(91*j+(stateAt a f j).i)) (lead (stateAt a f j).b) ∧
    drop x (n+1958*j)=stock f j := by
  induction j with
  | zero =>
    rw [stateAt,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact p.2
  | succ j ih =>
    obtain ⟨h,d⟩ := ih (fun k v => l k (by omega))
    have e := renew (by have := p.1;omega) h (d.trans (expose f j)) (l j (by omega))
    rw [stateAt,Nat.mul_succ 1958,Nat.mul_succ 91,←Nat.add_assoc]
    exact e

theorem read (p : Placed x n a f) (l : Legal a f j) :
    Seen x (1365*j) (n+1958*j) (stateAt a f j) := by
  rw [show 1365*j=15*(91*j) by omega]
  exact sample (by have := p.1;omega) (p.loop l).1

theorem phases (p : Placed x n a f) (l : Legal a f j) :
    let w := stateAt a f j
    let q := f j
    let m := n+1958*j
    Seen x (1365*j+180) (m+266) ⟨w.i,w.first q⟩ ∧
    Seen x (1365*j+855) (m+1245) ⟨w.i+(w.first q).toNat,w.last q⟩ ∧
    Seen x (1365*j+1350) (m+1958) ⟨w.credit q,w.last q⟩ := by
  obtain ⟨h,d⟩ := p.loop l
  rw [show 1365*j=15*(91*j) by omega]
  exact cuts (by have := p.1;omega) h (d.trans (expose f j))

theorem disabled (p : Placed x n a f) (l : Legal a f j) :
    probe x n j=false ↔ ¬(stateAt a f j).enabled (f j) := by
  obtain ⟨h,d⟩ := p.loop l
  rw [probe,show 1365*j=15*(91*j) by omega]
  exact debit (by have := p.1;omega) h (d.trans (expose f j))

theorem earlier (p : Placed x n a f) :
    Legal a f j ↔ ∀k<j,probe x n k=true := by
  constructor
  · intro l k v
    have e := p.disabled (j:=k) (fun r h => l r (by omega))
    cases u : probe x n k
    · exact (e.mp u (l k v)).elim
    rfl
  intro h k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l
    have e := p.disabled (j:=k) (fun r v => ih r v (by omega))
    exact Classical.byContradiction (fun g => Bool.false_ne_true ((e.mpr g).symm.trans (h k l)))

theorem firstLow (p : Placed x n a f) :
    ((∀k<j, probe x n k=true) ∧ probe x n j=false) ↔
      Legal a f j ∧ ¬(stateAt a f j).enabled (f j) := by
  rw [←p.earlier]
  exact and_congr_right (p.disabled (j:=j))

theorem forever (p : Placed x n a f) :
    (∀j,probe x n j=true) ↔ ∀j,Legal a f j := by
  exact ⟨fun h _ => p.earlier.mpr (fun k _ => h k),
    fun h j => p.earlier.mp (h (j+1)) j (by omega)⟩

end Placed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
