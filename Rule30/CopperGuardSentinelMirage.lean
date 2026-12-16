import Rule30.CopperGuardSentinelVisit

/-!
An exact empty parse on a genuine physical row need not be a
visited command. Whenever a guarded command actually runs, an
earlier row has its rank and gives both empty readings. It
accepts only the empty tape and has no outgoing Move.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age body parse)
open Queue.Flare.Focus.Path (live state)

variable (p : Program) (w : Word)

def mirage (i : Nat) := reference p w i+2^(key p w i+2)

theorem emptyAge (i : Nat) :
    (carrier p w).E+mirage p w i=age (key p w i) [] := by
  have a := startAge p w i
  rw [age,body,mirage,reference,prior,Nat.pow_add]
  omega

theorem emptyReading (i : Nat) :
    report p w i (mirage p w i) ∧ bit p w i (oriented p w i (mirage p w i))=false := by
  have a : (carrier p w).E+mirage p w i=age (key p w i) (packed []) := emptyAge p w i
  rw [report,read,read,read]
  exact ⟨(pair (startAge p w i) a).1.mpr rfl,raw (startAge p w i) a⟩

theorem emptyParse (i m k : Nat) (v : Word) :
    parse (carrier p w) m (film p w (mirage p w i)) k v=true ↔ key p w i=k ∧ v=[] := by
  rw [real]
  exact Queue.Binary.parsed _ (emptyAge p w i) (Nat.zero_le _) k v

theorem noEdge (i d : Nat) : ¬edge p w (mirage p w i) d := by
  rintro ⟨k,b,v,a,_⟩
  exact List.cons_ne_nil _ _ ((emptyParse p w i _ k _).mp a).2

theorem early (i : Nat) (h : live p w (i+1)) :
    0<mirage p w i ∧ mirage p w i<strobe p w i := by
  have g := date p w i (fun j e => h j (by omega))
  have z := emptyAge p w i
  have n : (state p w i).tape≠[] := h i (by omega)
  have a : 0<body (packed (state p w i).tape) := by
    have e := present (state p w i).tape
    rw [valid,decide_eq_true n] at e
    have := of_decide_eq_true e
    omega
  have d : age (key p w i) []<age (key p w i) (packed (state p w i).tape) := by
    rw [age,age,body]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  exact ⟨Nat.add_pos_right _ (Nat.two_pow_pos _),by omega⟩

theorem unvisited (i : Nat) (h : live p w (i+1)) (k : Nat) :
    ¬Visit p w k (mirage p w i) := by
  intro v
  obtain ⟨l,e⟩ := authentic p w v
  have z := ((socket p w).genuine (input p w) l).2
  rw [←e] at z
  change parse (carrier p w) _ ((carrier p w).row _) _ _=true at z
  rw [←real] at z
  obtain ⟨rfl,_⟩ := (emptyParse p w i _ k _).mp z
  exact (Nat.ne_of_lt (early p w i h).2) ((command p w i _).mp v).2

theorem between {j v n : Nat} (e : Visit p w j v) (l : 0<n) (r : n<v)
    (a : ∀ k, ¬Visit p w k n) :
    ∃ k u d, k<j ∧ Visit p w k u ∧ edge p w u d ∧ u<n ∧ n<u+d := by
  induction e with
  | start => omega
  | @step j u d h m ih =>
    rcases Nat.lt_trichotomy n u with b|b|b
    · obtain ⟨k,t,s,g,v,w,z⟩ := ih b
      exact ⟨k,t,s,by omega,v,w,z⟩
    · exact False.elim (a j (b.symm ▸ h))
    exact ⟨j,u,d,by omega,h,m,b,r⟩

theorem gap (i : Nat) (h : live p w (i+1)) :
    ∃ k u d, k<key p w i ∧ Visit p w k u ∧ edge p w u d ∧
      u<mirage p w i ∧ mirage p w i<u+d :=
  between p w ((command p w i _).mpr ⟨fun j a => h j (by omega),rfl⟩)
    (early p w i h).1 (early p w i h).2 (unvisited p w i h)

end Rule30.Copper.GuardSentinel
