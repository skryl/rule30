import Rule30.PacketTargetFlow

/-!
The repeated flip packet forms a fixed 456-cell left background.
Every phase has a short synchronizing word. A known left tail at
any future tick therefore forces a known initial left tail.
-/
namespace Rule30.Diagonal.Packets.Ground
open Packet Plan.Packed
open Forward (packet)
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def right (x : Row) (t : Nat) : Row := fun i => run x t (i+t)

theorem step (x : Row) (t : Nat) (i : Int) :
    right x (t+1) i =
      localRule (right x t i) (right x t (i+1)) (right x t (i+2)) := by
  rw [right,run,Rule30.step]
  unfold right
  congr 2 <;> omega

theorem add (x : Row) (t k : Nat) : right x (t+k) = right (right x t) k := by
  induction k with
  | zero => funext i;simp [right,run]
  | succ k ih => funext i;rw [← Nat.add_assoc,step,step,ih]

def stock (i : Int) := (packet 1).testBit ((i+4)%456).toNat

theorem tile (a : Int) (ok : (a+4)%456=0) :
    Has stock a 456 (packet 1) := by
  intro i hi
  rw [stock,show ((a+i+4)%456).toNat=i by omega]

theorem period (t : Nat) (i : Int) : right stock t (i-456) = right stock t i := by
  induction t generalizing i with
  | zero =>
    simp only [right,run,Int.natCast_zero,Int.add_zero]
    rw [stock,stock,show (i-456+4)%456=(i+4)%456 by omega]
  | succ t ih =>
    rw [step,step,show i-456+1=i+1-456 by omega,show i-456+2=i+2-456 by omega,
        ih,ih,ih]

private theorem loop :
    agree 456 (evolve (join 1 456 (packet 1) (packet 1)) 12) (packet 1) = true := by
  decide +kernel

private theorem period_of {t p : Nat} {x : Row}
    (blocks : ∀ a : Int, (a+4)%456=0 → Has x a 456 p) (small : t≤12)
    (ok : agree 456 (evolve (join 1 456 p p) t) p = true) :
    right x t = x := by
  funext i
  let a := i-(i+4)%456
  have ha : (a+4)%456=0 := by unfold a;omega
  have h := blocks a ha
  have g := h.append (blocks (a+↑(456:Nat)) (by omega))
  have e := (g.after (m:=456) t (by omega)).replace (Nat.le_refl _) ok
  let j := (i-a).toNat
  have lt : j<456 := by unfold j a;omega
  have b := e j lt
  have c := h j lt
  rw [show a+↑t+↑j=i+↑t by unfold j a;omega] at b
  rw [show a+↑j=i by unfold j a;omega] at c
  rw [right,← b,c]

theorem cycle : right stock 12 = stock := period_of tile (by decide) loop

theorem reduced (t : Nat) : right stock t = right stock (t%12) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t<12
    · rw [Nat.mod_eq_of_lt lt]
    · conv => lhs;rw [show t=12+(t-12) by omega, add,cycle,ih (t-12) (by omega)]
      rw [show (t-12)%12=t%12 by omega]

private def syncAt (t : Nat) := [4,13,4,8,1,8,3,9,5,9,39,12][t]?.getD 0

private theorem digits (t : Fin 12) :
    let r := syncAt t.val
    let x := evolve (packet 1) t.val
    r<40 ∧ x.testBit r=false ∧ x.testBit (r+1)=false ∧
      x.testBit (r+2)=true ∧ x.testBit (r+3)=false := by
  decide +revert +kernel

def Sync (x : Row) (i : Int) :=
  x i=false ∧ x (i+1)=false ∧ x (i+2)=true ∧ x (i+3)=false

theorem sync (t : Nat) (n : Int) :
    ∃ i, n-512 ≤ i ∧ i+3 ≤ n ∧ Sync (right stock t) i := by
  let a := n-43-(n-43+4)%456
  let u := t%12
  have lt : u<12 := by unfold u;omega
  let r := syncAt u
  have h := (tile a (by unfold a;omega)).after (m:=43) u (by omega)
  have e := digits ⟨u,lt⟩
  dsimp only at e
  have small : r<40 := e.1
  have v (k : Nat) (hk : k<4) : right stock t (a+r+k) = (evolve (packet 1) u).testBit (r+k) := by
    rw [reduced]
    have z := h (r+k) (by omega)
    rw [show a+↑u+↑(r+k:Nat)=a+r+k+u by omega] at z
    exact z.symm
  refine ⟨a+r,by unfold a;omega,by unfold a;omega,?_⟩
  have v₀ := v 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Nat.add_zero] at v₀
  exact ⟨v₀.trans e.2.1,(v 1 (by decide)).trans e.2.2.1,
    (v 2 (by decide)).trans e.2.2.2.1,(v 3 (by decide)).trans e.2.2.2.2⟩

end Rule30.Diagonal.Packets.Ground
