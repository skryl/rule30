import Rule30.LampStopQuintWakeCycle

/-!
The full counter covers a smaller retained two-bit system. One bit
persists and one toggles. Every two-input Boolean function is exposed
at every visit.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

def span (b c : Bool) := if b then (if c then 133 else 134) else if c then 132 else 134
def mark (b c : Bool) := word b (if c then 1 else 0)
def Pair (x : Row) (j : Int) (b c : Bool) := Patch x j (span b c) (mark b c)

variable {x : Row} {j : Int} {b c : Bool} {i : Index}

theorem Patch.reduce {n w m v : Nat} (h : Patch x j n w)
    (e : accepts ⟨n,w,false⟩ m v=true) : Patch x j m v := by
  constructor
  · exact h.1
  have p : Fits x j ⟨n,w,false⟩ := ⟨h.2,by simp⟩
  simpa [run] using recover (t:=0) p e

theorem Live.pair (h : Live x j b i) : Pair x j b (lo i) := by
  have e : ∀u k, accepts ⟨size u k,word u k,false⟩ (span u (lo k)) (mark u (lo k))=true :=
    by decide +kernel
  exact Patch.reduce h (e b i)

theorem Pair.step (h : Pair x j b c) : Pair (run x 90) (j-30) b (!c) := by
  have e : ∀u d, check (span u d) (mark u d) (span u (!d)) (mark u (!d))=true :=
    by decide +kernel
  exact Patch.move h (e b c)

theorem Pair.visit (h : Pair x j b c) (k : Nat) :
    Pair (run x (90*k)) (j-30*k) b (c ^^ (k%2==1)) := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    have f : (c ^^ ((k+1)%2==1))=(!(c ^^ (k%2==1))) := by
      have e : ((k+1)%2==1)=(!(k%2==1)) := by apply Bool.eq_iff_iff.mpr;simp;omega
      rw [e];cases c <;> cases k%2==1 <;> rfl
    rw [f,Nat.mul_succ,run_add,show j-30*↑(k+1:Nat)=j-30*↑k-30 by omega]
    exact ih.step

def tap : Fin 16 → Nat
  | 0 => 2 | 1 => 114 | 2 => 72 | 3 => 16
  | 4 => 91 | 5 => 71 | 6 => 97 | 7 => 83
  | 8 => 62 | 9 => 73 | 10 => 75 | 11 => 64
  | 12 => 7 | 13 => 76 | 14 => 70 | _ => 0

theorem Pair.gate (h : Pair x j b c) (g : Fin 16) :
    x (j+tap g)=g.val.testBit (2*b.toNat+c.toNat) := by
  have e : ∀ (g : Fin 16) u d, tap g<span u d ∧
      (mark u d).testBit (tap g)=g.val.testBit (2*u.toNat+d.toNat) := by decide +kernel
  exact (h.2 _ (e g b c).1).trans (e g b c).2

theorem Pair.probes (h : Pair x j b c) :
    x (j+7)=b ∧ x (j+75)=c ∧ x (j+62)=(b&&c) ∧ x (j+66)=(b&&c) := by
  have q : ∀u d, 75<span u d ∧ (mark u d).testBit 7=u ∧ (mark u d).testBit 75=d ∧
      (mark u d).testBit 62=(u&&d) ∧ (mark u d).testBit 66=(u&&d) := by decide +kernel
  obtain ⟨l,f,g,r,s⟩ := q b c
  exact ⟨(h.2 7 (by omega)).trans f,(h.2 75 l).trans g,
    (h.2 62 (by omega)).trans r,(h.2 66 (by omega)).trans s⟩

end Rule30.LampStop.Quint.Wake
