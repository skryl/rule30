import Rule30.ForwardLoomBraidBell110DockStation

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Gate
open Rule30.Packet (Has agree)
open Pulse110 (Phase stored)
open Routing.Op (LeftEq readied)

def put (x : Row) (a b : Bool) := edit (edit x 1 a) 2 b

def Switched (x : Row) (n : Nat) (a b : Bool) (t : Nat) :=
  if t<period*n then run x t else run (put (run x (period*n)) a b) (t-period*n)
def Change (n : Nat) (a b : Bool) (t : Nat) :=
  t≥period*n ∧ t%69936=1338 ∧ (a || b)=true

variable {x : Row} {a b c e : Bool}

theorem other (x : Row) (a b : Bool) (j : Int) (l : j≠1) (r : j≠2) :
    put x a b j=x j := by simp [put,edit,Ne.symm l,Ne.symm r]

theorem Loaded.put (h : Loaded x a b c e) (u v : Bool) :
    Loaded (Gate.put x u v) u v c e := by
  refine ⟨?_,?_⟩
  · intro j l
    rw [other _ _ _ _ (by omega) (by omega)]
    exact h.1 _ l
  intro i l
  by_cases g : i=1
  · subst i
    rw [(inputs u v c e).1]
    simp [Gate.put,edit]
  by_cases r : i=2
  · subst i
    rw [(inputs u v c e).2.1]
    simp [Gate.put,edit]
  have w : ∀a b c e u v : Bool,∀j : Fin 8,j.val≠1 → j.val≠2 →
      (packet a b c e).testBit j.val=(packet u v c e).testBit j.val := by decide +kernel
  rw [other _ _ _ _ (by omega) (by omega)]
  exact (w u v c e a b ⟨i,l⟩ g r).trans (h.2 i l)

theorem Loaded.hold (h : Loaded x false false true true) (n : Nat) :
    Loaded (run x (period*n)) false false true true := by
  cases n with
  | zero => exact h
  | succ n => exact h.back n

theorem pulse (a b : Bool) : value a b true true=false ↔ (a || b)=true := by
  cases a <;> cases b <;> decide

theorem spatial (h : Loaded x false false true true) (n : Nat) (a b : Bool) (t : Nat) :
    Cert.detector.fires (Switched x n a b t) ↔ Change n a b t := by
  rw [Switched,Change]
  split
  · rw [h.spatial]
    exact iff_of_false (fun u => Bool.noConfusion u.2) (by omega)
  rename_i g
  rw [((h.hold n).put a b).spatial,pulse,show (t-period*n)%69936=t%69936 by
    unfold period at *;omega]
  exact ⟨fun e => ⟨by omega,e⟩,fun e => e.2⟩

theorem vertical (h : Loaded x false false true true) (n : Nat) (a b : Bool) (t : Nat) :
    Matches (fun r => Switched x n a b r sensor) t ↔ Change n a b t := by
  by_cases p : t<period*n
  · have q : Matches (fun r => Switched x n a b r sensor) t ↔ mark x t := by
      apply forall_congr'
      intro i
      change Switched x n a b (t+i.val) sensor=_ ↔ run x (t+i.val) sensor=_
      rw [Switched]
      split
      · rfl
      rename_i g
      have e : run (put (run x (period*n)) a b) (t+i.val-period*n) sensor=
          run (run x (period*n)) (t+i.val-period*n) sensor := by
        apply light_cone
        intro j _ u
        unfold sensor at u
        exact other _ _ _ _ (by omega) (by omega)
      rw [e,←run_add,Nat.add_sub_of_le (by omega)]
    rw [q,h.vertical,Change]
    exact iff_of_false (fun u => Bool.noConfusion u.2) (by omega)
  have q : Matches (fun r => Switched x n a b r sensor) t ↔
      mark (put (run x (period*n)) a b) (t-period*n) := by
    apply forall_congr'
    intro i
    change Switched x n a b (t+i.val) sensor=_ ↔ run _ (t-period*n+i.val) sensor=_
    rw [Switched,if_neg (by omega),show t+i.val-period*n=t-period*n+i.val by omega]
  rw [q,((h.hold n).put a b).vertical,pulse,Change,
    show (t-period*n)%69936=t%69936 by unfold period at *;omega]
  exact ⟨fun e => ⟨by omega,e⟩,fun e => e.2⟩

theorem first (h : Loaded x false false true true) (n : Nat) (a b : Bool)
    (g : (a || b)=true) :
    let x' := Switched x n a b
    (∀t,t<period*n+1338 → ¬Cert.detector.fires (x' t)) ∧
    ∀k,Cert.detector.fires (x' (period*(n+k)+1338)) := by
  constructor
  · intro t l p
    obtain ⟨u,v,_⟩ := (spatial h n a b t).mp p
    unfold period at *
    omega
  intro k
  apply (spatial h n a b _).mpr
  unfold Change period
  exact ⟨by omega,by omega,g⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.Gate
