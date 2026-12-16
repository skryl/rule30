import Rule30.DoubleRelayBobbinWeaveCounterFinite

/-! Executable lookup in a finite instruction alphabet. A program
over Fin n has a complete enumeration without any search. For a
different state type, a list covering the program states supplies
a partial inverse even if it contains duplicates. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type} {n : Nat}

def letters (n : Nat) : List (Cell (Fin n)) := List.ofFn decode

theorem letters_size (n : Nat) : (letters n).length=1280*n := List.length_ofFn

theorem letters_mem (s : Cell (Fin n)) : s∈letters n :=
  List.mem_ofFn.mpr ⟨code id s,decode_code s⟩

theorem letters_nodup (n : Nat) : (letters n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j a b d
  simp only [letters,List.getElem_ofFn,ne_eq]
  intro e
  have h := congrArg (code id) e
  rw [code_decode,code_decode] at h
  exact (Nat.ne_of_lt d) (congrArg Fin.val h)

def lookup (f : Q → Fin n) (qs : List Q) (i : Fin n) : Option Q :=
  qs.find? (fun q => decide (f q=i))

def changePC (s : Cell (Fin n)) (q : Q) : Cell Q :=
  ⟨q,s.phase,s.x,s.y,s.first,s.middle,s.active,s.digit,s.test⟩

def restore (f : Q → Fin n) (qs : List Q) (s : Cell (Fin n)) : Option (Cell Q) :=
  (lookup f qs s.pc).map (changePC s)

def decode? (f : Q → Fin n) (qs : List Q) (i : Fin (1280*n)) : Option (Cell Q) :=
  restore f qs (decode i)

def alphabet (f : Q → Fin n) (qs : List Q) : List (Cell Q) :=
  (letters n).filterMap (restore f qs)

variable {f : Q → Fin n} {qs : List Q}

theorem lookup_left (inj : ∀a b,f a=f b → a=b) (q : Q) (a : q∈qs) :
    lookup f qs (f q)=some q := by
  unfold lookup
  cases h : qs.find? (fun x => decide (f x=f q)) with
  | none => exact False.elim (List.find?_eq_none.mp h q a (decide_eq_true rfl))
  | some x =>
    have e : f x=f q := of_decide_eq_true (List.find?_some (p:=fun u => decide (f u=f q)) h)
    rw [inj x q e]

theorem partial_inverse (inj : ∀a b,f a=f b → a=b) (s : Cell Q) (a : s.pc∈qs) :
    decode? f qs (code f s)=some s := by
  rw [decode?,decoded,restore]
  simp only [lookup_left inj _ a]
  rfl

theorem restored {s : Cell (Fin n)} {v : Cell Q} (h : restore f qs s=some v) :
    decode (code f v)=s := by
  rw [restore] at h
  cases d : lookup f qs s.pc with
  | none => rw [d] at h;contradiction
  | some q =>
    simp only [d,Option.map] at h
    cases h
    have e : f q=s.pc := of_decide_eq_true (List.find?_some (p:=fun u => decide (f u=s.pc)) d)
    rw [decoded]
    simp only [changePC,e]

theorem partial_sound {i : Fin (1280*n)} {v : Cell Q} (h : decode? f qs i=some v) :
    code f v=i := by rw [←code_decode (code f v),restored h,code_decode]

theorem complete (inj : ∀a b,f a=f b → a=b) (cover : ∀q,q∈qs) (s : Cell Q) :
    s∈alphabet f qs :=
  List.mem_filterMap.mpr ⟨_,letters_mem _,partial_inverse inj s (cover _)⟩

theorem distinct (f : Q → Fin n) (qs : List Q) : (alphabet f qs).Nodup := by
  apply List.Pairwise.filterMap _ _ (letters_nodup n)
  intro i j h a u b v e
  subst b
  exact h ((restored u).symm.trans (restored v))

theorem size_le (f : Q → Fin n) (qs : List Q) : (alphabet f qs).length≤1280*n :=
  Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq (letters_size n))

/-- An injection suffices for existence even without an executable
enumeration of the program states. The constructive forms above take
the list of program states explicitly. -/
theorem finite (inj : ∀a b,f a=f b → a=b) :
    ∃w : List (Cell Q),w.length≤1280*n ∧ w.Nodup ∧ ∀s,s∈w := by
  have partialList (k : Nat) : ∃v : List Q,∀q,(f q).val<k → q∈v := by
    induction k with
    | zero => exact ⟨[],fun _ e => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨v,a⟩ := ih
      by_cases h : ∃x,(f x).val=k
      · obtain ⟨x,d⟩ := h
        refine ⟨x::v,fun q e => ?_⟩
        by_cases z : (f q).val=k
        · exact List.mem_cons.mpr (Or.inl (inj _ _ (Fin.ext (z.trans d.symm))))
        exact List.mem_cons_of_mem _ (a _ (by omega))
      exact ⟨v,fun q e => a q (by have : (f q).val≠k := fun z => h ⟨q,z⟩;omega)⟩
  obtain ⟨qs,h⟩ := partialList n
  exact ⟨alphabet f qs,size_le _ _,distinct _ _,complete inj (fun q => h _ (f q).isLt)⟩

end Rule30.DoubleRelay.Bobbin.Weave.Counter
