import Rule30.CompassQueueFlareGrowthMixed

/-! A finite quiet interval, advanced by one packet or any
specified number of packets, with time charged in source steps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
open Pulse (Word)
open CTS (Config next)

def Safe (s : Config program) (t : Nat) :=
  ∀ i<t,¬target.marked (iterateSource next s i)

theorem Safe.limit {s : Config program} {t u : Nat} (h : Safe s t) (l : u≤t) : Safe s u :=
  fun i g => h i (by omega)

theorem Safe.step {s : Config program} {t : Nat} (h : Safe s (t+1)) :
    ¬target.marked s ∧ Safe (next s) t :=
  ⟨h 0 (by omega),fun i g => h (i+1) (by omega)⟩

theorem through (j : Nat) (u v : Word) (t : Nat) (h : Safe (row j (u++v)) (u.length+t)) :
    ¬Seen 3 j u ∧ Safe (row (j+u.length) (v++flat (packets j u))) t := by
  induction u generalizing j v with
  | nil => simpa [Seen,packets,flat] using h
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add] at h
    obtain ⟨e,g⟩ := h.step
    rw [first] at e
    rw [nextRow,List.append_assoc] at g
    obtain ⟨n,z⟩ := ih _ _ g
    rw [Seen,List.length_cons,packets,flatAppend,←List.append_assoc v,
      show j+(u.length+1)=j+1+u.length by omega]
    exact ⟨fun f => f.elim e n,z⟩

def Window (r : Bool) (v : Word) (t : Nat) := Safe (row (even r) (flat v)) t
def Aside (r : Bool) (v : Word) (t : Nat) := Safe (row (odd r) (flat v)) t

theorem readEven (r a : Bool) (v : Word) (t : Nat) (h : Window r (a::v) (6+t)) :
    (r=false ∨ a=true) ∧ Window (r ^^ a) (v++spawn r a) t := by
  have l : (packet a).length≤6 := by cases a <;> decide
  obtain ⟨p,q⟩ := through (even r) (packet a) (flat v) t
    (Safe.limit h (by omega))
  rw [result] at q
  exact ⟨by cases r <;> cases a <;> simp_all [even,Seen,packet,flag,out],q⟩

theorem readOdd (r a : Bool) (v : Word) (t : Nat) (h : Aside r (a::v) (6+t)) :
    a=false ∧ Aside r (v++if r then [true] else []) t := by
  have l : (packet a).length≤6 := by cases a <;> decide
  obtain ⟨p,q⟩ := through (odd r) (packet a) (flat v) t
    (Safe.limit h (by omega))
  have e : a=false := by cases r <;> cases a <;> simp_all [odd,Seen,packet,flag,out]
  subst a
  refine ⟨rfl,?_⟩
  rw [Aside,flatAppend]
  cases r <;> exact q

theorem traverse (r : Bool) (u v : Word) (t : Nat)
    (h : Window r (u++v) (6*u.length+t)) :
    Window (parity r u) (v++children r u) t := by
  induction u generalizing r v with
  | nil => simpa [parity,children] using h
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,show 6*(u.length+1)+t=6+(6*u.length+t) by omega] at h
    have p := (readEven _ _ _ _ h).2
    rw [List.append_assoc] at p
    rw [parity,children,←List.append_assoc]
    exact ih _ _ p

theorem missed (r : Bool) (u v : Word) (h : Aside r (u++v) (6*u.length)) :
    true∉u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append,List.length_cons,show 6*(u.length+1)=6+(6*u.length) by omega] at h
    obtain ⟨p,q⟩ := readOdd _ _ _ _ h
    rw [List.append_assoc] at q
    simp [p,ih _ q]

theorem oddEnough (r : Bool) (v : Word) (h : Aside r v (6+6*v.length)) : Odd r v := by
  rw [oddTest]
  have a : Aside r (v++[]) (6*v.length) := by
    rw [List.append_nil]
    exact Safe.limit h (by omega)
  refine ⟨missed r v [] a,?_⟩
  cases r
  · exact .inl rfl
  right
  cases v with
  | nil => simp
  | cons a v =>
    have p := (readOdd _ _ _ _ h).2
    have f : Aside true ((v++[true])++[]) (6*(v++[true]).length) := by simpa using p
    exact False.elim (missed _ _ _ f (by simp))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Classify
