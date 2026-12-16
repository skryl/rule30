import Rule30.CopperGuardBankSource

/-!
The second generated decision reaches phase F. A low drains in
the region of empty instructions. A high places at least one
new one at a future occurrence of F on every return.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (after)
open Queue.Flare.Focus.Path (state live plus)

variable {t x y : Word} {b : Bool} {k : Nat}

theorem transition (t x : Word) (i j : Nat) :
    current t x (i+j)=after (current t x i) j := plus _ i j

theorem before (a : ¬CTS.halted (current t x k)) :
    live (program t) (input x) (k+1) := by
  intro i h e
  change CTS.halted (current t x i) at e
  apply a
  rw [show k=i+(k-i) by omega,transition,Siren.freeze e]
  exact e

theorem bound (c : CTS.Config (program t)) (m : Nat) :
    c.tape.length≤(after c m).tape.length+m := by
  induction m generalizing c with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have a : c.tape.length≤(CTS.next c).tape.length+1 := by
      cases c with
      | mk p w =>
        cases w with
        | nil => simp
        | cons b w => cases b <;> simp [CTS.next]
    have z := ih (CTS.next c)
    change c.tape.length≤(after (CTS.next c) m).tape.length+(m+1)
    omega

theorem common (e : t=x++b::y) :
    live (program t) (input x) (finish t+1) := by
  apply before
  rw [regrown e]
  cases b <;> simp [CTS.halted,cfg,packet]

theorem active (e : t=x++false::y) :
    live (program t) (input x) (stop t y) := by
  intro i h a
  by_cases z : i<finish t
  · exact common e i (by omega) a
  change CTS.halted (current t x i) at a
  rw [show i=finish t+(i-finish t) by omega,transition,regrown e] at a
  have l := bound (cfg t (finish t) (packet false y)) (i-finish t)
  rw [show (after (cfg t (finish t) (packet false y)) (i-finish t)).tape=[] from a] at l
  change (extra y).length+1≤0+(i-finish t) at l
  unfold stop room at h
  omega

def safe (c : CTS.Config (program t)) :=
  ∃ u v : Word, c.tape=u++true::v ∧ (c.phase.val+u.length)%(program t).size=finish t

theorem valid (t : Word) : finish t<(program t).size := by rw [many,width];omega

theorem carries {c : CTS.Config (program t)} (a : safe c) : safe (CTS.next c) := by
  obtain ⟨u,v,h,e⟩ := a
  cases c with
  | mk p w =>
    change w=u++true::v at h
    subst w
    change (p.val+u.length)%(program t).size=finish t at e
    cases u with
    | nil =>
      rw [List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt p.isLt] at e
      have f : p=(cfg t (finish t) []).phase := by
        apply Fin.ext
        change p.val=finish t%(program t).size
        rw [e,Nat.mod_eq_of_lt (valid t)]
      let s := (program t).size
      let j := s-1-v.length%s
      have d := Nat.mod_lt v.length (program t).positive
      have g : j<s := by unfold j s;omega
      have r : (program t).rules p=crown t := by rw [f];exact (reset t).head
      have z : crown t=List.replicate j true++true::List.replicate (s-j-1) true := by
        rw [crown,←many]
        change List.replicate s true=_
        conv => lhs;rw [show s=j+(s-j-1+1) by omega,copies,List.replicate_succ]
      refine ⟨v++List.replicate j true,List.replicate (s-j-1) true,?_,?_⟩
      · change v++(program t).rules p=_
        rw [r,z,List.append_assoc]
      change ((p.val+1)%s+(v++List.replicate j true).length)%s=finish t
      rw [List.length_append,List.length_replicate,Nat.mod_add_mod,e,
        show finish t+1+(v.length+j)=finish t+(v.length+(j+1)) by omega]
      have m : (v.length+(j+1))%s=0 := by
        rw [←Nat.mod_add_mod,show v.length%s+(j+1)=s by unfold j s;omega,Nat.mod_self]
      rw [←Nat.add_mod_mod,m,Nat.add_zero,Nat.mod_eq_of_lt (valid t)]
    | cons b u =>
      refine ⟨u,v++if b then (program t).rules p else [],?_,?_⟩
      · cases b <;> simp [CTS.next]
      change ((p.val+1)%(program t).size+u.length)%(program t).size=finish t
      rw [Nat.mod_add_mod,show p.val+1+u.length=p.val+(u.length+1) by omega]
      exact e

theorem persists (e : t=x++true::y) (i : Nat) : safe (current t x (finish t+i)) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,regrown e]
    refine ⟨[],false::extra y,rfl,?_⟩
    change (finish t%(program t).size+0)%(program t).size=finish t
    rw [Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (valid t)]
  | succ i ih =>
    rw [←Nat.add_assoc,transition]
    exact carries ih

theorem stays (e : t=x++true::y) (i : Nat) : ¬CTS.halted (current t x i) := by
  by_cases h : i<finish t
  · exact common e i (by omega)
  rw [show i=finish t+(i-finish t) by omega]
  obtain ⟨u,v,a,_⟩ := persists e (i-finish t)
  simp [CTS.halted,a]

theorem lives (e : t=x++b::y) (i : Nat) (a : b=true ∨ i≤stop t y) :
    live (program t) (input x) i := by
  cases b
  · exact fun j h => active e j (by simp at a;omega)
  exact fun j _ => stays e j

theorem stops (e : t=x++b::y) :
    Halts CTS.next CTS.halted (CTS.initial (program t) (input x)) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,empty e⟩ rfl
  exact iff_of_false (fun ⟨j,h⟩ => stays e j h) (by decide)

end Rule30.Copper.GuardBank
