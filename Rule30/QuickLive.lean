import Rule30.QuickBeacons

/-!
A certificate for activating one detector stream at a selected clock
position. Only the other detector is required to remain silent during
initialization. Afterward the enabled stream continues indefinitely.
-/
namespace Rule30.Quick.Route

abbrev Warm (x : Nat) (w : Bool) (k : Nat) :=
  (∀ d : Fin k, (d.val%4=0 → (sweep x d.val).testBit 0=false) ∧
    ¬Lit (sweep x d.val) (!w)) ∧
  Frame (sweep x k) w ∧ Ready (sweep x k >>> spot w)

def memoryAt (x : Nat) (w : Bool) (k : Nat) := sweep x k >>> spot w

variable {x y k : Nat} {w : Bool}

theorem Warm.transfer (h : Warm y w k) (p : Agree x y (20+k)) : Warm x w k := by
  constructor
  · intro d
    have e := prefixSame (d:=d.val) (p.smaller (by omega))
    obtain ⟨a,b⟩ := h.1 d
    exact ⟨fun u => (e 0 (by decide)).trans (a u),fun v => b ((litAgree e _).mp v)⟩
  have e := prefixSame p
  have upper : spot w≤15 := by cases w <;> decide
  refine ⟨fun i => (e i.val (by omega)).trans (h.2.1 i),?_⟩
  have a : Agree (sweep x k >>> spot w) (sweep y k >>> spot w) 3 := by
    intro i hi
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,e _ (by omega)]
  exact a.ready (by decide) h.2.2

theorem Warm.run (h : Warm x w k) (t : Nat) (ht : t≤k) :
    Rule30.run (Watched.state 0 x) t=Watched.state t (sweep x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,ih (by omega),Watched.one t _ (h.1 ⟨t,by omega⟩).1,sweep]

theorem Warm.mount (h : Warm x w k) (hk : k%4=1) :
    Mounted (Rule30.run (Watched.state 0 x) k) w (memoryAt x w k) := by
  have e : Watched.state k (sweep x k)=Watched.state 37 (sweep x k) := by
    funext i
    simp only [Watched.state,Watched.wall,hk,show 37%4=1 by rfl]
  rw [h.run _ (by omega),e]
  exact Frame.mount h.2.1

theorem Warm.inactive (h : Warm x w k) (hk : k%4=1) :
    ¬(beacon (!w)).eventually (Watched.state 0 x) := by
  rintro ⟨t,u⟩
  by_cases e : t<k
  · rw [h.run t (by omega),matchTag] at u
    apply (h.1 ⟨t,e⟩).2
    intro i
    have a := u i
    have b : 1≤fromSite (!w) := by cases w <;> decide
    rw [show (↑(fromSite (!w)):Int)+↑i.val=1+↑(fromSite (!w)-1+i.val:Nat) by omega,
      Watched.right] at a
    exact a
  apply (h.mount hk).dark h.2.2 (t-k)
  rw [←run_add,show k+(t-k)=t by omega];exact u

theorem Warm.ongoing (h : Warm x w k) (hk : k%4=1) (n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ Quick.transfer (word (memoryAt x w k) i)=true ∧
       (beacon w).fires (Rule30.run (Watched.state 0 x) (k+(8*i+6)))) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ ¬(beacon w).fires (Rule30.run (Watched.state 0 x) (k+(8*i+6)))) := by
  simpa only [←run_add] using (h.mount hk).ongoing h.2.2 n

theorem Warm.accepts (h : Warm x w k) (hk : k%4=1) (v : Bool) :
    (beacon v).eventually (Watched.state 0 x) ↔ v=w := by
  constructor
  · intro z
    apply Classical.byContradiction
    intro p
    have e : v=(!w) := by cases v <;> cases w <;> simp_all
    rw [e] at z
    exact h.inactive hk z
  rintro rfl
  obtain ⟨i,_,_,_,p⟩ := (h.ongoing hk 0).1
  exact ⟨_,p⟩

private theorem clean : ∀ w a b : Bool, ∀ d : Fin 37,
    ¬Lit (sweep (seed w a b) d.val) (!w) := by decide +kernel

theorem warm (w a b : Bool) (u : Nat) : Warm (load w a b u) w 37 := by
  have p := prepared w a b u
  refine ⟨fun d => ⟨(p.1 d).1,?_⟩,p.2.1,p.ready⟩
  have e := prefixSame (d:=d.val) ((Agree.of_or (seed w a b) u 57).smaller (by omega))
  exact fun h => clean w a b d ((litAgree e _).mp h)

theorem accepts (w a b : Bool) (u : Nat) (v : Bool) :
    (beacon v).eventually (initial w a b u) ↔ v=w :=
  (warm w a b u).accepts (by decide) v

theorem ongoing (w a b : Bool) (u n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ transfer (word (memory w a b u) i)=true ∧
       (beacon w).fires (run (initial w a b u) (37+(8*i+6)))) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ ¬(beacon w).fires (run (initial w a b u) (37+(8*i+6)))) :=
  (warm w a b u).ongoing (by decide) n

end Rule30.Quick.Route
