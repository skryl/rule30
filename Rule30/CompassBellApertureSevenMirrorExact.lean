import Rule30.CompassBellApertureSevenMirrorBranch

/-!
The clock and every earlier token are consumed at their exact binary
lengths. The appendant substitution can consequently refer to the
same source step used by the ordered instruction theorem.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan Token Tag ScanHead

def Cross (q : Tag.Phase) (xs : List Token) (r : Tag.Phase) :=
  ∃ ys, ∀ w, table.Clear (table.state q (xs++w)) (table.encode xs).length (table.state r (w++ys))

theorem Cross.single (q : Tag.Phase) (a : Token) (ok : a≠flag) :
    Cross q [a] (q+offset a) := by
  refine ⟨table.output q a,?_⟩
  intro w
  let m := table.width a-table.addr a-1
  let v := List.replicate m false++table.encode w
  let i := table.position q a
  have p : table.Clear (table.state q ([a]++w)) (table.addr a) (table.raw i (true::v)) := by
    simp only [Table.state,Table.encode,List.singleton_append,List.flatMap_cons,Table.token,
      List.append_assoc,List.cons_append]
    exact table.zeros _ _ _
  have k : ¬table.Mark (table.raw i (true::v)) :=
    fun e => ok ((table.marked q a _).mp e).2
  have z : table.Clear (CTS.next (table.raw i (true::v))) m
      (table.state (q+table.delta a) (w++table.output q a)) := by
    rw [table.one,if_pos rfl,show i=table.position q a from rfl,table.rule]
    have b := table.zeros (table.position q a+1) m (table.encode w++table.encode (table.output q a))
    have c : table.position q a+1+m=table.boundary q+table.width a := by
      have := table.spacing a
      unfold Table.position m
      omega
    rw [c] at b
    unfold Table.raw at b
    rw [table.fresh] at b
    rw [show v=List.replicate m false++table.encode w from rfl,List.append_assoc,
      Table.state,show table.encode (w++table.output q a)=table.encode w++table.encode (table.output q a)
        by simp [Table.encode]]
    exact b
  have len : (table.encode [a]).length=table.addr a+(m+1) := by
    simp [Table.encode,Table.token,m]
  rw [len]
  exact p.add (.more k z)

theorem Cross.append {q r s : Tag.Phase} {xs zs : List Token} (p : Cross q xs r) (u : Cross r zs s) :
    Cross q (xs++zs) s := by
  obtain ⟨ys,v⟩ := p
  obtain ⟨us,z⟩ := u
  refine ⟨ys++us,?_⟩
  intro w
  have a := v (zs++w)
  have b := z (w++ys)
  simp only [List.append_assoc] at a b ⊢
  rw [show table.encode (xs++zs)=table.encode xs++table.encode zs by simp [Table.encode],List.length_append]
  exact a.add b

theorem Cross.cells (q : Nat → Tag.Phase) (x : Nat → Token)
    (h : ∀ i,x i≠flag) (r : ∀ i,q i+offset (x i)=q (i+1)) (n : Nat) :
    Cross (q 0) (Scan.cells n x) (q n) := by
  induction n with
  | zero => exact ⟨[],fun w => by simp [Scan.cells,parts,Table.encode];exact .nil _⟩
  | succ n ih =>
    rw [longer,←r]
    exact ih.append (Cross.single _ _ (h n))

theorem counted (k d i : Nat) (x : Line) (u : 0<k) :
    Cross 0 (preamble k d i x) 0 := by
  have p := Cross.cells (fun j => Scan.phase (accum (stage 0) j)) (fun j => kc (stage 0 j))
    (fun _ => by simp) (fun j => by rw [offset,plus,Scan.sum];rfl) (Scan.period k)
  rw [firstPhase k u] at p
  have a := p.append (Cross.single 0 sc (by simp))
  have b := Cross.cells (fun _ => 0) (fun j => symbol d (x j)) (fun _ => by simp [symbol])
    (fun _ => rfl) i
  exact a.append b

end Rule30.Watched.Control.Seven.Edge.Anchor
