import Rule30.QuickLibraryRankGate

/-!
Lift each finite check to the ordinary infinite row. Only the rays
strictly above the address receive assumptions. The tests with a cell
replaced start after the corresponding ordinary write or reload.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier Packet Rule30.Plan.Packed

def data (x : Row) (r : Int) (u : Nat) : Quad := (atDate x r u, moving x u (r-3))

def edited (x : Row) (r : Int) (s t : Nat) (a : Bool) :=
  moving (Seal.edit (moving x s) (Seal.target r a)) (t-s) (r-3)

def Writes (x : Row) (r : Int) (d : Distance) (p : Plan) : Prop :=
  let a := (data x r p.loadAt).1
  let w := data x r p.writeAt
  let v := (data x r p.addAt).2
  a.1=(x r ^^ nominal d) ∧
  w.1=Seal.flip a ∧
  v=(w.2 ^^ Seal.choose a.1 w.1 ^^ p.sign) ∧
  edited x r p.writeAt p.addAt a.1=(!v) ∧
  edited x r p.writeAt p.addAt (!a.1)=v

def Recalls (x : Row) (r : Int) (p : Plan) (g k : Bool) : Prop :=
  let a := (data x r p.loadAt).1
  let f := p.recall a.1 g k
  let old := previous a g k
  let v := (data x r f.add).2
  Seal.choose (!a.1) (data x r f.see).1=old ∧
  v=((data x r p.addAt).2 ^^ old ^^ f.sign) ∧
  edited x r f.see f.add (!a.1)=(!v) ∧
  Seal.choose (!a.1) (data x r f.pairAt).1=old ∧
  Seal.choose a.1 (data x r f.pairAt).1=Seal.choose a.1 (data x r p.writeAt).1 ∧
  ((data x r f.pairAt).1.1 || moving x f.pairAt (r+1))=true

variable {x : Row} {r j : Int} {t z : Nat} {q b : Bool} {d : Distance}

private theorem whole (h : WideDrive x r t j q b) (e : r=j-↑d.val) :
    ∃ u : Fin 16, Has x (r-3) 324 (frame d q b u.val) := by
  let f := fun i : Nat => x (r-3+↑i)
  have small : pack f 4<16 := pack_lt _ _
  have a : Has x (r-3) 4 (pack f 4) := by
    intro i hi
    simp [pack_bit,hi,f]
  obtain ⟨v,g,z⟩ := h
  refine ⟨⟨_,small⟩,a.append (m:=320) ?_⟩
  intro i hi
  rw [Nat.testBit_shiftRight,g.frame _ (by omega),z _ (by omega),
    show j-16+↑(17-d.val+i:Nat)=r-3+↑(4:Nat)+↑i by omega]

private theorem moved {n : Nat} (h : Has x (r-3) n z) (s m : Nat) (le : m+2*s≤n) :
    Has (moving x s) (r-3) m (Packet.evolve z s) := by
  intro i hi
  rw [h.after s le i hi,moving,show r-3+↑s+↑i=r-3+↑i+↑s by omega]

private theorem view (h : Has x (r-3) 324 z) (k : Nat) (le : k≤160) :
    grab z k=data x r k := by
  have a := moved h k 4 (by omega)
  unfold grab data atDate Seal.read
  dsimp only
  rw [a 3 (by decide),a 2 (by decide),a 1 (by decide),a 0 (by decide),
    show r-3+↑(3:Nat)=r by omega,show r-3+↑(2:Nat)=r-1 by omega,
    show r-3+↑(1:Nat)=r-2 by omega,show r-3+↑(0:Nat)=r-3 by omega]

private theorem gate (h : Has x (r-3) 324 z) (s : Nat) (le : s≤158) :
    (Packet.evolve z s).testBit 4=moving x s (r+1) := by
  rw [moved h s 5 (by omega) 4 (by decide),show r-3+↑(4:Nat)=r+1 by omega]

private theorem changed {n : Nat} (h : Has x (r-3) n z) (a : Bool) :
    Has (Seal.edit x (Seal.target r a)) (r-3) n (z ^^^ (1 <<< (if a then 1 else 2))) := by
  intro i hi
  let k := if a then 1 else 2
  have e : r-3+↑i=Seal.target r a ↔ i=k := by
    unfold k Seal.target
    cases a <;> simp <;> omega
  change (z ^^^ (1 <<< k)).testBit i=_
  simp only [Seal.edit,e,Nat.testBit_xor,h _ hi,Nat.testBit_shiftLeft]
  by_cases f : i=k
  · simp [f]
  by_cases p : i<k
  · simp [show ¬k≤i by omega,f]
  have u : (1 : Nat).testBit (i-k)=false := by
    rw [show 1=(2:Nat)^0 by decide,Nat.testBit_two_pow,decide_eq_false (by omega)]
  simp [f,u]

private theorem compare (h : Has x (r-3) 324 z) (s v : Nat) (a : Bool) (sv : s<v) (le : v≤160) :
    tweak z s v a=edited x r s v a := by
  have m := moved h s (1+2*(v-s)) (by omega)
  have f := moved (changed m a) (v-s) 1 (by omega) 0 (by decide)
  rw [show r-3+↑(0:Nat)=r-3 by omega] at f
  exact f

theorem write (h : WideDrive x r t j q b) (e : r=j-↑d.val) :
    Writes x r d (plan d q b) := by
  obtain ⟨u,v⟩ := whole h e
  have c := work d q b u
  have a := basic d q b
  dsimp only [Work] at c
  dsimp only at a
  rw [view v _ (by omega),view v _ (by omega),view v _ (by omega),v 3 (by decide),
    show r-3+↑(3:Nat)=r by omega,compare v _ _ _ (by omega) (by omega),
    compare v _ _ _ (by omega) (by omega)] at c
  exact c

theorem recall (h : WideDrive x r t j q b) (e : r=j-↑d.val) (g k : Bool) :
    Recalls x r (plan d q b) g k := by
  obtain ⟨u,v⟩ := whole h e
  have c := next d q b u g k
  have a := dates d q b (data x r (plan d q b).loadAt).1.1 g k
  dsimp only [Next] at c
  dsimp only at a
  rw [view v (plan d q b).loadAt (by omega),view v _ (by omega),view v _ (by omega),
    view v _ (by omega),compare v _ _ _ (by omega) (by omega),
    view v _ (by omega),view v _ (by omega),gate v _ (by omega)] at c
  exact c

end Rule30.Quick.Seven.Library.Rank
