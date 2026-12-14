import Rule30.Quad.AmpGate

/-!
The six ticks after the write send the second member through the
packet to the next command. Both written values may be replaced
independently in the check. The outgoing carrier remains admissible.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Plan.Packed Glider

def pair (x : Row) (i : Int) : Fin 4 :=
  ⟨pack (fun k => x (i+k)) 2,pack_lt _ 2⟩

theorem pairHas (x : Row) (i : Int) : Has x i 2 (pair x i).val := by
  intro k hk
  simp [pair,pack_bit,hk]

def mask (w : Nat) (u v : Bool) :=
  (if u then 2^(w-2) else 0) ||| (if v then 2^(w-4) else 0)

variable {x y : Row} {j lo : Int} {q u v : Bool} {g : Op} {a w n : Nat}

theorem Changes.has (h : Changes x y j u v lo) (b : Has x (j-↑w) n a)
    (l : lo≤j-↑w) (p : 4≤w) (r : n≤w+3) : Has y (j-↑w) n (a ^^^ mask w u v) := by
  intro k hk
  rw [Nat.testBit_xor,b _ hk,h _ (by omega) (by omega)]
  have eq : j-↑w+↑k=j-2 ↔ w-2=k := by omega
  have eq' : j-↑w+↑k=j-4 ↔ w-4=k := by omega
  cases u <;> cases v <;> simp [mask,Nat.testBit_two_pow,eq,eq']
  all_goals first | omega | (split <;> simp_all <;> omega)

private def identify (a : Nat) : Fin 3 :=
  if a.testBit 4 then 2 else if a.testBit 2 then 1 else 0

private def pass (g : Op) (m : Fin 3) (q : Bool) (k : Fin 4) (u v : Bool) : Nat :=
  evolve (evolve (join 1 19 (join 1 14 g.pack (mark m q)) k.val) 2 ^^^ mask 14 u v) 6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem check (d e z : Bool) (m : Fin 3) (q : Bool) (k : Fin 4) (u v : Bool) :
    let g : Op := ⟨d,e,z⟩
    let a := pass g m q k u v
    agree 5 a (mark (identify a) (g.next q ^^ v))=true := by
  decide +revert +kernel

theorem Armed.substitute (h : Armed x j q g) (edit : Changes (frame x 2) y j u v (j-14)) :
    Port (frame y 6) (j-14) (g.next q ^^ v) := by
  obtain ⟨m,hp⟩ := h.port
  have r : Has x (j-14+↑(14:Nat)) 5 (mark m q) := by simpa using hp
  let k := pair x (j-14+↑(19:Nat))
  have b := h.data
  unfold At at b
  have c := b.append r
  have a := Glider.after (c.append (pairHas _ _)) 2 (m:=17) (by decide)
  have e := edit.has (w:=14) a (by omega) (by decide) (by decide)
  refine ⟨identify (pass g m q k u v), (Glider.after e 6 (m:=5) (by decide)).replace
    (Nat.le_refl _) ?_⟩
  exact check g.d g.e g.z m q k u v

theorem Armed.send (h : Armed x j q g) : Port (frame x 8) (j-14) (g.next q) := by
  have c := h.substitute (unchanged _ _ _)
  rwa [←add,Bool.xor_false] at c

/-- A physical read of the current value, including after substitutions. -/
theorem Armed.readE (h : Armed x j q g) (edit : Changes (frame x 2) y j u v (j-14)) :
    frame y 6 (j-14)=(y (j-4) ^^ g.z) := by
  rw [(h.substitute edit).bits.1,(h.correct edit).2,Op.next]
  simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

end Rule30.Quad.Amp
