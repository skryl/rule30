import Rule30.CompassBellApertureSevenAskCheck
import Rule30.CompassBellApertureSevenAskGate

namespace Rule30.Watched.Control.Seven.Edge.Ask

def load : List Bool → Rail → Rail
  | [],r => r
  | c::cs,r => shove (load cs r) c

theorem joined (cs ds : List Bool) (r : Rail) :
    load (cs++ds) r=load cs (load ds r) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,load,load,ih]

def Seen (a b : Bool) (t : Nat) (s : Row) :=
  (t=9 → s 3=(a && b) ∧ ((a && b)=true → s 1=false ∧ s 2=true)) ∧
  (t=24 → s 3=false)

variable {a b : Bool} {x t : Nat}

theorem inspect_ok {r : Rail} (h : inspect a b t (x%2^12)=true) :
    Seen a b t (build r x) := by
  have p : build r x 1=x.testBit 0 := Control.right _ _ 0
  have q : build r x 2=x.testBit 1 := Control.right _ _ 1
  have e : build r x 3=x.testBit 2 := Control.right _ _ 2
  rw [Seen,p,q,e]
  constructor
  · intro u
    rw [inspect,if_pos u] at h
    cases k : a && b
    · rw [k,if_neg (by decide),Bool.not_eq_true'] at h
      exact ⟨(initial x 12 2 (by decide)).trans h,by simp⟩
    rw [k,if_pos rfl,beq_iff_eq,Nat.mod_mod_of_dvd _ (by decide : 8∣2^12)] at h
    have f (i : Nat) (l : i<3) : x.testBit i=(6:Nat).testBit i := by
      rw [initial x 3 i l,show x%2^3=6 from h]
    rw [f 2 (by decide),f 1 (by decide),f 0 (by decide)]
    decide
  intro u
  rw [inspect,u,if_neg (by decide),if_pos rfl,Bool.not_eq_true'] at h
  exact (initial x 12 2 (by decide)).trans h

theorem walk {q : List Nat} {cs : List Bool} (r : Rail) (u : x%2^12∈q)
    (h : verify a b t cs q=true) :
    let s := build (load cs r) x
    (∃ y,accept (transition a b) y ∧ run s cs.length=build r y) ∧
      ∀ j (l : j<cs.length),run s j 0=cs[j] ∧ Seen a b (t+j) (run s j) := by
  induction cs generalizing t q x with
  | nil =>
    rw [verify] at h
    exact ⟨⟨x,List.contains_iff_mem.mp (List.all_eq_true.mp h _ u),rfl⟩,by simp⟩
  | cons c cs ih =>
    rw [verify,Bool.and_eq_true] at h
    have v := List.all_eq_true.mp h.1 _ u
    rw [Bool.and_eq_true] at v
    have l : c=false → x.testBit 0=false := by
      intro e
      rw [initial x 12 0 (by decide)]
      simpa [e] using v.1
    have z : run (build (load (c::cs) r) x) 1=build (load cs r) (tick c x) :=
      Control.one _ _ _ l
    obtain ⟨⟨y,d,f⟩,k⟩ := ih (covered u c) h.2
    refine ⟨⟨y,d,?_⟩,?_⟩
    · rw [List.length_cons,Nat.add_comm,run_add,z]
      exact f
    intro j m
    cases j with
    | zero => exact ⟨rfl,inspect_ok v.2⟩
    | succ j =>
      rw [List.getElem_cons_succ,show j+1=1+j by omega,run_add,z,←Nat.add_assoc]
      exact k j (by simpa using m)

theorem execute (a : Bool) (r : Rail) (h : accept b x) :
    let s := build (load (word a) r) x
    (∃ y,accept (transition a b) y ∧ run s (word a).length=build r y) ∧
      ∀ j (l : j<(word a).length),run s j 0=(word a)[j] ∧ Seen a b j (run s j) := by
  simpa only [Nat.zero_add] using walk r h (trial a b)

theorem steady : load (word false) (Harbor.rail 0)=Harbor.rail 0 := by
  have h (t n : Nat) :
      load ((List.range n).map (fun i => Harbor.clock (t+i))) (Harbor.rail (t+n))=
        Harbor.rail t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,load,show t+(n+1)=t+1+n by omega]
      rw [show (fun i => Harbor.clock (t+i)) ∘ Nat.succ =
        (fun i => Harbor.clock (t+1+i)) by
          funext i;rw [Function.comp_apply,show t+i.succ=t+1+i by omega],
        ih]
      exact Harbor.restore t
  have z := h 0 15
  rw [show Harbor.rail (0+15)=Harbor.rail 0 from Harbor.period 0] at z
  exact z

end Rule30.Watched.Control.Seven.Edge.Ask
