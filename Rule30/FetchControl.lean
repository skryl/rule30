import Rule30.FetchUncompute

/-!
The intermediate Toffoli output has an independent causal effect
on the next command. In the branch s=x=0 the next selector is its
complement, even though the old target is restored five ticks later
in an intact run.
-/
namespace Rule30.Fetch
open Packet Plan.Packed Stride
open Forward (put)
open Diagonal.Packets.Ground (right)

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

theorem deliver (h : Ready r j s p) (x y z : Bool) :
    Ready (run (commit r j x y z) 126) (j-146) (send s x y z) (skip p 1) := by
  have a := sound (committed h x y z) (Cert.forward _ _ _ _ _ _)
  rw [Cert.costs.2.2.2.2,show j-730+↑(126:Nat)=j-604 by omega] at a
  have v := Has.split (n:=458) (m:=4) (a:=code (p 1)) (b:=state (send s x y z)) a
  constructor
  · rw [show j-146=j-604+↑(458:Nat) by omega]
    exact v.2
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-146) 0=j-604 by change j-146-458=j-604;omega]
    exact v.1
  | succ k =>
    have b := choose_new h x y
    intro i hi
    rw [show reader.command (skip p 1 (k+1))=reader.command (p (k+1+1)) by rfl,
      b.tape (k+1) i hi]
    change i<458 at hi
    rw [show 147=21+126 by decide,run_add]
    apply light_cone
    intro l _ hc
    change l≤j-146-458*(↑(k+1)+1)+↑i+126 at hc
    rw [commit,put,if_neg (by omega)]

theorem relay (h : Ready r j s p) (x y z : Bool) :
    let w := commit r j x y z
    run w 5 (j-80)=erase s (p 0).2 y z ∧
    run w 126 (j-146)=send s x y z ∧
    run w 263 (j-211)=send s x y z ∧
    run w 264 (j-211)=command (send s x y z) (p 1).2 := by
  have g := deliver h x y z
  have a := (gate g).2.1
  have b := (overwrite g).2
  rw [← run_add,show j-146-65=j-211 by omega] at a b
  exact ⟨(second_gate h x y z).2.2.2,incoming g,a,b⟩

theorem twice (h : Ready r j false p) (x y z : Bool) :
    run (write r j x y) 21 (j-85)=(x ^^ y) ∧
    run (commit r j x y z) 5 (j-80)=(z ^^ ((p 0).2 && y)) := by
  have a := (first_gate h x y).2.2.2
  have b := (second_gate h x y z).2.2.2
  simp only [toggle,erase,Bool.not_false,Bool.true_and,Bool.false_or] at a b
  exact ⟨a,b⟩

theorem expose (h : Ready r j false p) (y z : Bool) :
    let w := commit r j false y z
    run w 5 (j-80)=(z ^^ ((p 0).2 && y)) ∧
    run w 263 (j-211)=(!z) ∧
    run w 264 (j-211)=command (!z) (p 1).2 :=
  ⟨(twice h false y z).2,(relay h false y z).2.2⟩

theorem propagate (h : Ready r j false p) (y z : Bool) (k : Nat) :
    let a := commit r j false y z
    let b := commit r j false y (!z)
    let i := j-276-458*(↑k:Int)
    let t := 126+312*k
    right a (t+129) (i-199)=right b (t+129) (i-199) ∧
    right a (t+165) (i-234)=right b (t+165) (i-234) ∧
    (right a (t+138) (i-199)≠right b (t+138) (i-199) ↔
      ∀ l<k,(p (l+1)).1=(p (l+1)).2) := by
  let i := j-276-458*(↑k:Int)
  let t := 126+312*k
  have g (v : Bool) : Step (commit r j false y v) t i
      (eval (!v) (skip p 1) k) (p (k+1)) := by
    have a := (deliver h false y v).run valid k
    rw [show reader.position (j-146) k=i+4+↑t by
      change j-146+↑k*((312:Int)-458)=i+4+↑t
      unfold t i;omega,show reader.ticks=312 by rfl,← run_add] at a
    simpa only [Nat.zero_add] using effect (j:=i) (t:=t) a
  have a := g z
  have b := g (!z)
  have e (c d w : Bool) : command c w≠command d w ↔ c≠d := by decide +revert
  have nz : (!z)≠(!(!z)) := by cases z <;> decide
  change right _ (t+129) (i-199)=_ ∧ right _ (t+165) (i-234)=_ ∧ _
  rw [a.storedB,b.storedB,a.copied,b.copied,a.xor,b.xor,e,apart,and_iff_right nz]
  exact ⟨rfl,rfl,Iff.rfl⟩

end Rule30.Fetch
