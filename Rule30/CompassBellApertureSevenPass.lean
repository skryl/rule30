import Rule30.CompassBellApertureSevenTable

/-!
Exact physical bit counts for token scans. A scan reads only its
starting prefix, with any suffix present, and checks every marker.
-/
namespace Rule30.Watched.Control.Seven.Tag.Table

variable {α : Type} [DecidableEq α]

inductive Clear (t : Table α) :
    CTS.Config t.program → Nat → CTS.Config t.program → Prop
  | nil (c) : Clear t c 0 c
  | more {c n d} : ¬t.Mark c → Clear t (CTS.next c) n d → Clear t c (n+1) d

variable {t : Table α} {c d f : CTS.Config t.program} {n m : Nat}

theorem Clear.add (a : t.Clear c n d) (b : t.Clear d m f) : t.Clear c (n+m) f := by
  induction a with
  | nil => rw [Nat.zero_add];exact b
  | more e _ ih => rw [Nat.succ_add];exact .more e (ih b)

theorem Clear.arrive (a : t.Clear c n d) (j : Nat) :
    iterateSource CTS.next c (n+j)=iterateSource CTS.next d j := by
  induction a with
  | nil => rw [Nat.zero_add]
  | more _ _ ih => rw [Nat.succ_add];exact ih

theorem Clear.avoid (a : t.Clear c n d) (h : m<n) :
    ¬t.Mark (iterateSource CTS.next c m) := by
  induction a generalizing m with
  | nil => omega
  | more e _ ih =>
    cases m with
    | zero => exact e
    | succ m => exact ih (by omega)

theorem Clear.push (a : t.Clear c n d) (h : Halts CTS.next t.Mark d) :
    Halts CTS.next t.Mark c := by
  obtain ⟨j,b⟩ := h
  exact ⟨n+j,by rw [a.arrive];exact b⟩

theorem Clear.shrink (a : t.Clear c n d) (b : t.Mark (iterateSource CTS.next c m)) :
    n≤m ∧ t.Mark (iterateSource CTS.next d (m-n)) := by
  have p : n≤m := Nat.le_of_not_gt fun h => a.avoid h b
  rw [←a.arrive,Nat.add_sub_of_le p]
  exact ⟨p,b⟩

variable (t)

theorem one (j : Nat) (b : Bool) (w : Bits) :
    CTS.next (t.raw j (b::w))=
    t.raw (j+1) (if b then w++t.program.rules (t.slot j) else w) := by
  have a : (j%t.size+1)%t.size=(j+1)%t.size := Nat.mod_add_mod _ _ _
  simp only [raw,CTS.next,raw]
  congr 1
  apply Fin.ext; exact a

theorem zeros (i n : Nat) (w : Bits) :
    t.Clear (t.raw i (List.replicate n false++w)) n (t.raw (i+n) w) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    apply Clear.more
    · intro e
      exact Bool.false_ne_true (Option.some.inj e.2)
    rw [one,if_neg (by decide),show i+(n+1)=i+1+n by omega]
    exact ih _

theorem marked (q : Phase) (a : α) (w : Bits) :
    t.Mark (t.raw (t.position q a) (true::w)) ↔ q=0 ∧ a=t.flag := by
  constructor
  · intro h
    have e : t.slot (t.position q a)=t.slot (t.position 0 t.flag) := h.1
    obtain ⟨u,v⟩ := t.decode q a
    rw [e,(t.decode 0 t.flag).1] at u
    rw [e,(t.decode 0 t.flag).2] at v
    exact ⟨u.symm,v.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

def Pass (q : Phase) (as : List α) (r : Phase) (bs : List α) : Prop :=
  ∀ w : List α, ∃ n, as.length≤n ∧
    t.Clear (t.state q (as++w)) n (t.state r (w++bs))

theorem step (q : Phase) (a : α) (ok : ¬(q=0 ∧ a=t.flag)) :
    t.Pass q [a] (q+t.delta a) (t.output q a) := by
  intro w
  let m := t.width a-t.addr a-1
  let u := List.replicate m false
  let v := u++t.encode w
  let i := t.position q a
  have p : t.Clear (t.state q ([a]++w)) (t.addr a) (t.raw i (true::v)) := by
    simp only [state,encode,List.singleton_append,List.flatMap_cons,token,List.append_assoc,
      List.cons_append]
    exact t.zeros _ _ _
  have k : ¬t.Mark (t.raw i (true::v)) := mt (t.marked q a _).mp ok
  have z : t.Clear (CTS.next (t.raw i (true::v))) m
      (t.state (q+t.delta a) (w++t.output q a)) := by
    rw [one,if_pos rfl,show i=t.position q a from rfl,t.rule]
    have b := t.zeros (t.position q a+1) m (t.encode w++t.encode (t.output q a))
    have c : t.position q a+1+m=t.boundary q+t.width a := by
      have := t.spacing a
      unfold position m
      omega
    rw [c] at b
    unfold raw at b
    rw [t.fresh] at b
    rw [show v=List.replicate m false++t.encode w from rfl,List.append_assoc,
      state,show t.encode (w++t.output q a)=t.encode w++t.encode (t.output q a) by simp [encode]]
    exact b
  exact ⟨_,by simp;omega,p.add (.more k z)⟩

theorem single (q : Phase) (a : α) (ok : a≠t.flag) :
    t.Pass q [a] (q+t.delta a) (t.output q a) :=
  t.step q a (fun g => ok g.2)

theorem empty (q : Phase) : t.Pass q [] q [] := by
  intro w
  simp only [List.nil_append,List.append_nil]
  exact ⟨0,Nat.le_refl _,.nil _⟩

variable {t} {q r s : Phase} {xs ys zs us : List α}

theorem Pass.append (a : t.Pass q xs r ys) (b : t.Pass r zs s us) :
    t.Pass q (xs++zs) s (ys++us) := by
  intro w
  obtain ⟨i,l,u⟩ := a (zs++w)
  obtain ⟨j,k,v⟩ := b (w++ys)
  simp only [List.append_assoc] at u v ⊢
  exact ⟨i+j,by rw [List.length_append];omega,u.add v⟩

theorem Pass.cons {a : α} (h : t.Pass q [a] r ys) (b : t.Pass r zs s us) :
    t.Pass q (a::zs) s (ys++us) := h.append b

theorem Pass.run (a : t.Pass q xs r ys) :
    ∃ n, xs.length≤n ∧ t.Clear (t.state q xs) n (t.state r ys) := by
  simpa using a []

theorem Pass.expose (a : t.Pass q xs 0 ys) (zs : List α) :
    t.reach q (xs++t.flag::zs) := by
  obtain ⟨_,_,p⟩ := a (t.flag::zs)
  apply p.push
  have u : t.state 0 ((t.flag::zs)++ys)=
      t.raw (t.boundary 0) (List.replicate (t.addr t.flag) false++
        true::(List.replicate (t.width t.flag-t.addr t.flag-1) false++t.encode (zs++ys))) := by
    simp [state,encode,token]
  rw [u]
  apply (t.zeros _ _ _).push
  exact ⟨0,(t.marked _ _ _).mpr ⟨rfl,rfl⟩⟩

end Rule30.Watched.Control.Seven.Tag.Table
