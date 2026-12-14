import Rule30.Quad.DuplexCode

/-!
A 42-ray cone covers one eleven-tick transition. The two independent
diagnostic changes are at the stored D of the lower packet and the
addressed E of the upper packet, immediately after the writes.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Plan.Packed Glider

def Changes (x y : Row) (j : Int) (u v : Bool) (lo : Int) :=
  ∀ k,lo≤k → k≤j+19 → y k=(x k ^^ (if k=j-2 then u else if k=j+14 then v else false))

theorem unchanged (x : Row) (j lo : Int) : Changes x x j false false lo := by
  intro k _ _
  simp

def mask (w : Nat) (u v : Bool) :=
  (if u then 2^(w-2) else 0) ||| (if v then 2^(w+14) else 0)

variable {x y : Row} {j lo : Int} {f : Gate} {d q b u v : Bool} {a m w n : Nat}

theorem Changes.has (h : Changes x y j u v lo) (c : Has x (j-↑w) n a)
    (l : lo≤j-↑w) (p : 2≤w) (r : n≤w+20) : Has y (j-↑w) n (a ^^^ mask w u v) := by
  intro k hk
  rw [Nat.testBit_xor,c _ hk,h _ (by omega) (by omega)]
  have e : j-↑w+↑k=j-2 ↔ w-2=k := by omega
  have t : j-↑w+↑k=j+14 ↔ w+14=k := by omega
  cases u <;> cases v <;> simp [mask,Nat.testBit_two_pow,e,t]
  all_goals first | omega | (split <;> simp_all <;> omega)

def result (a m : Nat) (c u v : Bool) (k : Fin 16) : Nat :=
  evolve (evolve (join 1 38 (join 1 18 a (header m c)) k.val) 2 ^^^ mask 18 u v) 9

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem firstCheck (f : Gate) (b d q u v : Bool) (k : Fin 16) :
    agree 20 (result (beginWord f d) (base b) (q ^^ b) u v k)
      (header (middle f (d ^^ u)) (q ^^ v))=true := by
  cases b <;> cases d <;> cases q <;> decide +revert +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem secondCheck (f : Gate) (d q v : Bool) (k : Fin 16) :
    agree 20 (result (code f).bridge (middle f d) q false v k)
      (header (base (code f).bias) (eval f d (q ^^ v) ^^ (code f).bias))=true := by
  decide +revert +kernel

private theorem pass {z : Nat} (p : At x j a) (c : Header x j m q)
    (e : Changes (frame x 2) y j u v (j-18))
    (ok : ∀ k,agree 20 (result a m q u v k) z=true) :
    Has (frame y 9) (j-18) 20 z := by
  have t : Has x (j-18+↑(18:Nat)) 20 (header m q) := by simpa using c
  let i := j-18+↑(18+20:Nat)
  let read (k : Nat) := x (i+k)
  have high : Has x i 4 (pack read 4) := by
    intro k hk
    simp [pack_bit,read,hk]
  unfold At at p
  have h := Glider.after ((p.append t).append high) 2 (m:=38) (by decide)
  have g := e.has (w:=18) h (by omega) (by decide) (by decide)
  have r := Glider.after g 9 (m:=20) (by decide)
  have o := ok ⟨pack read 4,pack_lt _ _⟩
  exact r.replace (Nat.le_refl _) o

theorem First.substitute (h : First x j b f d q) (e : Changes (frame x 2) y j u v (j-18)) :
    Active (frame y 9) j f (d ^^ u) (q ^^ v) :=
  pass h.lower h.upper e (firstCheck f b d q u v)

theorem First.restore (h : First x j b f d q) : Active (frame x 11) j f d q := by
  have a := h.substitute (unchanged _ _ _)
  rwa [←add,Bool.xor_false,Bool.xor_false] at a

theorem Second.substitute (h : Second x j f d q)
    (e : Changes (frame x 2) y (j-18) false v (j-18-18)) :
    Header (frame y 9) (j-36) (base (code f).bias) (eval f d (q ^^ v) ^^ (code f).bias) := by
  rw [show j-36=j-18-18 by omega]
  exact pass h.lower (m:=middle f d) (q:=q) h.upper e (secondCheck f d q v)

theorem Second.send (h : Second x j f d q) :
    Header (frame x 11) (j-36) (base (code f).bias) (eval f d q ^^ (code f).bias) := by
  have a := h.substitute (unchanged _ _ _)
  rwa [←add,Bool.xor_false] at a

end Rule30.Quad.Duplex
