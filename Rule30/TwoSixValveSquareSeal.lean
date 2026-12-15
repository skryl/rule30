import Rule30.TwoSixValveSquareEdit

/-!
Initialize the lock at the selected ray itself. All taps through
that ray keep their measured values. Fill only the remaining digit
bits and the new sentinel, using a normal physical first-hit request.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Track (Port Ready Move)
open Log (address)

def anchor (s : Board) (i : Nat) : Port := ⟨i,Track.key s 0 i,0⟩

def Seal (s : Board) (i k d : Nat) (v : Port) :=
  Move s (anchor s (i+k)) 0 (6-k) (fun j => Log.target d (k+j)) (3-k) v

structure Prefix (s : Board) (o : Nat) (w : List Nat) : Prop where
  legal : Log.legal w
  word : ∀ j (l : j<w.length), Log.cell s o j=w[j]

def Pinned (s : Board) (i k d : Nat) := ∀ j, j<k → s.read (i+j)=d.testBit j

variable {s : Board} {v u : Port} {i k d o j : Nat} {w : List Nat}

theorem anchored (h : Calibrated s) (i : Nat) : Track.Valid s (anchor s i) := ⟨h,rfl⟩

theorem close (h : Calibrated s) (i k d : Nat) : ∃ v, Seal s i k d v :=
  (anchored h _).move 0 (6-k) (fun j => Log.target d (k+j)) (3-k)

theorem Seal.kept (h : Calibrated s) (e : Seal s i k d v) (l : j<i+k) :
    (s.after v.now).read j=s.read j := by
  rw [←Pipe.read h,Move.kept (anchored h _) e (by omega) l]
  change Pipe.input s 0 j=_
  rw [Pipe.read h,Log.after_zero]

theorem Seal.target (h : Calibrated s) (e : Seal s i k d v) (b : k≤3)
    (p : Pinned s i k d) (l : j<6) :
    (s.after v.now).read (i+j)=Log.target d j := by
  by_cases a : j<k
  · rw [e.kept h (by omega),p j a,Log.target,if_pos (by omega)]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  have t := (Move.result (anchored h _) e (by omega)).2.2.2.2.1 r (by omega)
  rw [←Pipe.read h,←Nat.add_assoc]
  exact t

theorem Seal.ready (h : Calibrated s) (e : Seal s (address o w.length) k d v)
    (b : k≤3) (a : d<6) (y : Prefix s o w) (p : Pinned s (address o w.length) k d) :
    Ready s o (w++[d]) v := by
  obtain ⟨q,l,_,_,_,z,f,t⟩ := Move.result (anchored h _) e (by omega)
  simp only [anchor] at l f t
  have m : v.width=address o (w++[d]).length := by
    simp only [address,List.length_append,List.length_singleton] at l ⊢
    omega
  have r := fun j (g : j<6) => e.target h b p g
  refine ⟨q,by omega,m,⟨h.after _,?_,?_,?_⟩,z,?_,?_⟩
  · apply Log.legal_both.mpr
    exact ⟨y.legal,by simp [Log.legal];omega⟩
  · intro j x
    by_cases u : j<w.length
    · rw [List.getElem_append_left u,←y.word j u]
      have s0 : address o j+2<address o w.length+k := by unfold address;omega
      rw [Log.cell,Log.cell]
      rw [e.kept h (by omega),e.kept h (by omega),e.kept h s0]
    have j0 : j=w.length := by simp only [List.length_append,List.length_singleton] at x;omega
    subst j
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    have g := r 0 (by decide)
    rw [Nat.add_zero] at g
    rw [Log.cell]
    rw [g,r 1 (by decide),r 2 (by decide)]
    exact Log.decode d (by omega)
  · rw [Log.cell]
    rw [show address o (w++[d]).length=address o w.length+3 by
          simp only [address,List.length_append,List.length_singleton];omega,
        Nat.add_assoc,Nat.add_assoc,r 3 (by decide),r 4 (by decide),r 5 (by decide)]
    rfl
  · rw [show v.width+3=address o w.length+k+(6-k) by omega]
    exact f
  unfold Track.launch at t
  omega

end Rule30.Two.Six.Valve.Square
