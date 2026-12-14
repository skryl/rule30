import Rule30.Fanout

/-!
An unbounded sequence of nonlinear physical gates from a single 1.
Tap n toggles by a raw control whose truth table on the n earlier
logical bits has odd weight. Thus the full mixed Boolean derivative is
one, at every arity. The arity counts bits of the valid counter code.
-/
namespace Rule30.RawCounter
open Carrier
open Counter

def target (n t : Nat) := ray one t (tap n)
def source (n t : Nat) := ray one t (↑(tap n)-2)

def gate (w : List Bool) :=
  let n := w.length
  source n (ready n+dial (ready n) w n)

theorem next (n t : Nat) (r : ready n ≤ t) :
    target n (t+1) = (target n t ^^ source n t) := by
  rw [target,advance,localRule,(clock n).guard r,Bool.false_or,Bool.xor_comm]
  rfl

theorem early (n : Nat) : start n ≤ ready n := ready_mono (Nat.sub_le n 1)

@[simp] theorem count (t n : Nat) : (snapshot t n).length = n := by simp [snapshot]

theorem prepare (w : List Bool) :
    snapshot (ready w.length+dial (ready w.length) w w.length) w.length = w := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  have z := dial_spec w _ _ (early _) i hi'
  simpa [snapshot,List.getElem?_eq_getElem hi'] using z

theorem agrees (n s t : Nat) (hs : ready n ≤ s) (ht : ready n ≤ t)
    (eq : snapshot s n = snapshot t n) :
    Agree (↑(tap n)-1) (ray one s) (ray one t) := by
  have forward (s t : Nat) (a : ready n ≤ s) (le : s ≤ t)
      (e : snapshot s n = snapshot t n) :
      Agree (↑(tap n)-1) (ray one t) (ray one s) := by
    let r := (t-s)%2^n
    have p := ((clock n).prior.later (show ready n ≤ s+r by omega)).times ((t-s)/2^n)
    have q : s+r+2^n*((t-s)/2^n)=t := by
      rw [Nat.add_assoc]
      unfold r
      rw [Nat.mod_add_div]
      omega
    rw [Clock.Returns,q] at p
    have v : snapshot (s+r) n = snapshot s n := by
      rw [e]
      apply List.ext_getElem
      · simp
      intro i hi _
      have lt : i < n := by simpa using hi
      have := increasing lt
      simp only [snapshot,List.getElem_ofFn,read_eq]
      exact (p _ (by omega)).symm
    have d := Counter.scan (snapshot s n) s (by rw [count];exact Nat.le_trans (early n) a)
    rw [count] at d
    obtain ⟨k,_,_,uniq⟩ := d
    have zero := uniq 0 (Nat.pow_pos (by decide)) (by simp)
    have same := uniq r (Nat.mod_lt _ (Nat.pow_pos (by decide))) v
    rwa [show r=0 by omega,Nat.add_zero] at p
  by_cases order : t ≤ s
  · exact forward _ _ ht order eq.symm
  exact fun j hj => (forward _ _ hs (by omega) eq j hj).symm

theorem reads (n t : Nat) (h : ready n ≤ t) :
    gate (snapshot t n) = source n t := by
  unfold gate
  simp only [count]
  have e := prepare (snapshot t n)
  simp only [count] at e
  exact agrees n _ _ (by omega) h e _ (by omega)

theorem bits (n t : Nat) : snapshot t (n+1) = snapshot t n ++ [target n t] := by
  apply List.ext_getElem
  · simp
  intro i hi _
  by_cases lo : i<n
  · rw [List.getElem_append_left (by simp [lo])]
    simp only [snapshot,List.getElem_ofFn]
  · have eq : i=n := by rw [count] at hi;omega
    subst i
    rw [List.getElem_append_right (by simp)]
    simp only [count,Nat.sub_self,List.getElem_cons_zero,snapshot,List.getElem_ofFn,List.length_ofFn,target,read_eq]

theorem physical (w : List Bool) (c : Bool) :
    let x := Fanout.seed (w++[c])
    let j := (tap w.length:Int)
    x j = c ∧ x (j-1) = false ∧ x (j-2) = gate w ∧
    run x 1 (j-1) = (c ^^ gate w) := by
  let n := w.length
  let v := w++[c]
  let s := Fanout.phase v
  have len : v.length = n+1 := by simp [v,n]
  have hs : ready n ≤ s := by
    unfold s Fanout.phase
    rw [len]
    exact Nat.le_add_right (ready n) _
  have eq := Fanout.prepared_prefix v
  rw [len,Fanout.width] at eq
  have p : Fanout.seed v (tap n) = c := by
    rw [Fanout.stored v _ (by omega : n < v.length)]
    simp [v,n]
  have q : Fanout.seed v (↑(tap n)-1) = false :=
    (eq _ (by omega)).trans ((clock n).guard hs)
  have low : snapshot s n = w := by
    apply List.ext_getElem
    · simp [n]
    intro i hi hi'
    have l := increasing (show i < n from hi')
    simp only [snapshot,List.getElem_ofFn,read_eq]
    rw [← eq _ (by omega), Fanout.stored v _ (by omega : i < v.length)]
    exact List.getElem_append_left hi'
  have r : Fanout.seed v (↑(tap n)-2) = gate w := by
    have z := reads n s hs
    rw [low] at z
    exact (eq _ (by omega)).trans z.symm
  refine ⟨p,q,r,?_⟩
  change run (Fanout.seed v) 1 (↑(tap n)-1) = _
  rw [run,run,step,localRule,Int.sub_add_cancel,show (↑(tap n):Int)-1-1=↑(tap n)-2 by omega,
    p,q,r,Bool.false_or,Bool.xor_comm]

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity f n ^^ f n

theorem parity_add (f : Nat → Bool) (a b : Nat) :
    parity f (a+b) = (parity f a ^^ parity (fun i => f (a+i)) b) := by
  induction b with
  | zero => simp [parity]
  | succ b ih => rw [← Nat.add_assoc,parity,parity,ih,Bool.xor_assoc]

theorem parity_pair (f g : Nat → Bool) (n : Nat) :
    (parity f n ^^ parity g n) = parity (fun i => f i ^^ g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,parity,← ih]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
      by decide) _ _ _ _

/-- XOR over all choices of the last bit, then the next-to-last, etc. -/
def mixed : Nat → (List Bool → Bool) → Bool
  | 0,f => f []
  | n+1,f => mixed n (fun w => f (w++[false]) ^^ f (w++[true]))

theorem enumerate (n s : Nat) (r : start n ≤ s) (f : List Bool → Bool) :
    parity (fun i => f (snapshot (s+i) n)) (2^n) = mixed n f := by
  induction n generalizing f with
  | zero => simp [parity,snapshot,mixed]
  | succ n ih =>
    have low : start n ≤ s := Nat.le_trans (early n) r
    rw [Nat.pow_succ,Nat.mul_two,parity_add,parity_pair,mixed,← ih low]
    congr 1
    funext i
    have earlier : snapshot (s+(2^n+i)) n = snapshot (s+i) n := by
      apply List.ext_getElem
      · simp
      intro j hj _
      have lt : j<n := by simpa using hj
      simp only [snapshot,List.getElem_ofFn]
      rw [show s+(2^n+i)=s+i+2^n by omega]
      exact preserve lt (Nat.le_trans r (Nat.le_add_right ..))
    have flipAt : target n (s+(2^n+i)) = !target n (s+i) := by
      rw [show s+(2^n+i)=s+i+2^n by omega]
      exact (clock n).flip _ (Nat.le_trans r (Nat.le_add_right ..))
    rw [bits,bits,earlier,flipAt]
    cases target n (s+i) <;> simp [Bool.xor_comm]

theorem toggles (n s a : Nat) (r : ready n ≤ s) :
    target n (s+a) = (target n s ^^ parity (fun i => gate (snapshot (s+i) n)) a) := by
  induction a with
  | zero => simp [parity]
  | succ a ih =>
    rw [← Nat.add_assoc,next _ _ (by omega),ih,parity,reads _ _ (by omega),Bool.xor_assoc]

theorem full (n : Nat) : mixed n gate = true := by
  have a := toggles n (ready n) (2^n) (Nat.le_refl _)
  rw [enumerate _ _ (early n)] at a
  have p : target n (ready n+2^n) = !target n (ready n) := (clock n).flip _ (Nat.le_refl _)
  rw [p] at a
  exact (show ∀ a b : Bool, (!a)=(a ^^ b) → b=true by decide) _ _ a


theorem occurs {f : List Bool → Bool} {n : Nat} (p : mixed n f = true) :
    ∃ w, List.length w = n ∧ f w = true := by
  induction n generalizing f with
  | zero => exact ⟨[],rfl,p⟩
  | succ n ih =>
    rw [mixed] at p
    obtain ⟨w,len,g⟩ := ih p
    by_cases h : f (w++[false])
    · exact ⟨w++[false],by simp [len],h⟩
    simp [h] at g
    exact ⟨w++[true],by simp [len],g⟩

/-- Every individual logical input matters with a suitable setting
of the other logical inputs. -/
theorem essential {f : List Bool → Bool} {n : Nat} (p : mixed n f = true)
    (i : Nat) (hi : i < n) :
    ∃ u v, List.length u = i ∧ u.length+1+v.length=n ∧
      f (u++false::v) ≠ f (u++true::v) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [mixed] at p
    by_cases top : i=n
    · obtain ⟨w,len,z⟩ := occurs p
      exact ⟨w,[],by omega,by simp [len],
        (show ∀ a b : Bool, (a ^^ b) = true → a ≠ b by decide) _ _ z⟩
    obtain ⟨u,v,len,total,ne⟩ := ih p (by omega)
    by_cases e : f ((u++false::v)++[false]) = f ((u++true::v)++[false])
    · refine ⟨u,v++[true],len,by simp;omega,?_⟩
      rw [e] at ne
      simp only [List.append_assoc,List.cons_append,ne_eq,Bool.xor_right_inj] at ne
      exact ne
    · refine ⟨u,v++[false],len,by simp;omega,?_⟩
      simpa only [List.append_assoc,List.cons_append] using e

theorem depends (n i : Nat) (hi : i < n) :
    ∃ u v, List.length u = i ∧ u.length+1+v.length=n ∧
      gate (u++false::v) ≠ gate (u++true::v) := essential (full n) i hi

theorem operating (w : List Bool) (c : Bool) (t : Nat) :
    let x := Fanout.seed (w++[c])
    let j := (tap w.length:Int)
    let u := Fanout.observe w t
    ray x t (j-1) = false ∧ ray x t (j-2) = gate u ∧
    ray x (t+1) j = (ray x t j ^^ gate u) := by
  let v := w++[c]
  let s := Fanout.phase v
  have len : v.length=w.length+1 := by simp [v]
  have hs : ready w.length ≤ s+t := by
    unfold s Fanout.phase
    rw [len]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right ..)
  have eq := (Fanout.prepared_prefix v).after t
  rw [len,Fanout.width,← Carrier.add] at eq
  have observe : Fanout.observe w t = snapshot (s+t) w.length := by
    apply List.ext_getElem
    · simp
    intro i hi hi'
    have lt : i < w.length := by simpa using hi
    have le := Fanout.tap_lt lt
    have p := increasing lt
    simp only [Fanout.observe,snapshot,List.getElem_ofFn,read_eq]
    exact (((Fanout.append w [c]).after t _ (by omega)).symm).trans
      (eq _ (by omega))
  have q : ray (Fanout.seed v) t (↑(tap w.length)-1) = false :=
    (eq _ (by omega)).trans ((clock w.length).guard hs)
  have r : ray (Fanout.seed v) t (↑(tap w.length)-2) = gate (Fanout.observe w t) := by
    rw [observe,reads _ _ hs]
    exact eq _ (by omega)
  refine ⟨q,r,?_⟩
  change ray (Fanout.seed v) (t+1) (tap w.length) = _
  rw [advance,localRule,q,r,Bool.false_or,Bool.xor_comm]

end Rule30.RawCounter
