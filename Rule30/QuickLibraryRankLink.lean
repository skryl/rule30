import Rule30.QuickLibraryRankProgram

/-!
A successful comparison can reach another whole controller. At the
receiver the previous write has already occurred. The arriving scan
selects the other record. Both are then read together, with their own
return law, before the following scan at that receiver.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def nextLevel (n k : Nat) := n+(k+3)

def pairTime (j r : Int) (n : Nat) (p : Plan) (s : Keys) (m : Nat) :=
  (2*m+1)*periodAt n+(contact j r+pairAt p s false)

def arrives (j r : Int) (n m : Nat) := (2*m+1)*periodAt n+contact j r

variable {x y : Row} {j r u : Int} {n k : Nat} {p q : Plan} {s t : Keys}

theorem Device.farther (g : Device x j r n p s) (k : Nat) :
    let v := marker x j (nextLevel n k)
    v≤r-3-↑k ∧ ∃ q t, Device x j v (nextLevel n k) q t := by
  obtain ⟨i,l,b,h⟩ := g.source
  subst x
  have big : 1478≤nextLevel n k := by have := g.large; unfold nextLevel; omega
  obtain ⟨t,w⟩ := device g.aligned i l b big
  exact ⟨(g.range k 0).1,_,t,w⟩

theorem synchronize (y : Row) (n k m : Nat) :
    launch y n (round k m)=Courier.visit y (nextLevel n k) (2*m+1) := by
  rw [launch,number,level]
  rfl

theorem on_row (y : Row) (j r : Int) (n : Nat) (p : Plan) (s : Keys) (m : Nat) :
    meeting y j r n p s m=moving y (pairTime j r n p s m) := by
  simp only [meeting,row,front,Courier.visit,pairTime,←moving_add,Nat.add_assoc]

theorem Device.distance (g : Device x j r n p s) (h : Device x j u (nextLevel n k) q t) :
    u≤r-3-↑k := by
  rw [h.index]
  exact (g.range k 0).1

theorem Device.order (g : Device x j r n p s) (h : Device x j u (nextLevel n k) q t)
    (m : Nat) :
    pairTime j r n p s (round k m)+2<arrives j u (nextLevel n k) m ∧
    arrives j u (nextLevel n k) m<atWrite j u (nextLevel n k) q (2*m+1) ∧
    atWrite j u (nextLevel n k) q (2*m+1)<pairTime j u (nextLevel n k) q t m := by
  have lt := g.distance h
  have later : contact j r≤contact j u := by unfold contact hops; omega
  have eq : (2*round k m+1)*periodAt n+periodAt n=(2*m+1)*periodAt (nextLevel n k) := by
    rw [←Nat.succ_mul,show (2*round k m+1).succ=2*round k m+2 by rfl,number,nextLevel,periodAt,periodAt,Nat.pow_add 2 n (k+3)]
    simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  have a := g.timing false
  have b := h.timing false
  have f := g.space
  unfold pairTime arrives atWrite
  omega

theorem Device.route (g : Device x j r n p s) (h : Device x j u (nextLevel n k) q t)
    (e : Upper (u-1) y x) (m : Nat) :
    let b := round k m
    let f := launch y n b
    let c := earlier x j r n p 3
    let d := later x j r n p 3
    earlier y j r n p b=c ∧ later y j r n p b=d ∧
    Pair (meeting y j r n p s b) r false c d ∧
    First f j u ∧
    Pair (meeting y j u (nextLevel n k) q t m) u false
      (earlier y j u (nextLevel n k) q m) (later y j u (nextLevel n k) q m) := by
  have lt := g.distance h
  have a : Upper (r-1) y x := fun _ _ => e _ (by omega)
  have keep : Upper (r-3) y x := fun _ _ => e _ (by omega)
  have z := (g.program a (earlier x j r n p 3) (later x j r n p 3)).2.2.2 k m
  rw [g.keep keep] at z
  dsimp only
  rw [synchronize]
  exact ⟨z.1,z.2.1,z.2.2,h.end_scan e _,h.meet e _⟩

theorem Device.remote (g : Device x j r n p s) (h : Device x j u (nextLevel n k) q t)
    (e : Upper (u-1) y x) (m : Nat) :
    let b := round k m
    let f := launch y n b
    let a := front f j u
    let d := later y j u (nextLevel n k) q m
    First f j u ∧
    (input a u q).1=true ∧
    saved a u q=Seal.flip (input a u q) ∧
    moving a q.writeAt (u-2)=d ∧
    (data a u q.addAt).2=((data a u q.writeAt).2 ^^ d ^^ q.sign) := by
  have test := (g.route h e m).2.2.2.1
  have gate := h.stop e m
  have z := (h.runs y (prior e)).issue (2*m+1)
  dsimp only
  refine ⟨test,?_⟩
  rw [synchronize]
  refine ⟨gate,z.2.1,?_,z.2.2.1⟩
  unfold later result
  rw [gate]
  rfl

end Rule30.Quick.Seven.Library.Rank
