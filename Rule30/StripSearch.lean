import Rule30.StripStep

/-!
Narrow a list of allowed patterns, one set per tick. Each pass first
propagates restrictions back from the future and then into the future.
Slide the strip to the right and repeat. The calculation can retain
spurious patterns, but can never drop the actual pattern of an orbit.
-/
namespace Rule30.StripBits

def frame (x : Row) (p h : Nat) : Pattern :=
  fun i => x (↑(p + offset h i))

theorem site (x : Row) (p h j : Nat) (lt : j<13) :
    frame x p h ((h+j)%13) = x (↑(p+j)) := by rw [frame,place h j lt]

theorem evolves (x : Row) (p h : Nat) (e : 0<h) :
    Inside h (frame x p h) (frame (step x) p (h-1)) := by
  intro j hj
  rw [show h+j=h-1+(j+1) by omega,site _ _ _ _ (by omega),step,
      show h-1+(j+1)=h+j by omega,site _ _ _ _ (by omega),
      Nat.add_assoc h j 1,Nat.add_assoc h j 2,site _ _ _ _ (by omega),
      site _ _ _ _ (by omega)]
  congr 2 <;> omega

theorem slides (x : Row) (p h : Nat) :
    Apart (frame x p h) (frame x (p+1) (h+1)) h := by
  intro i hi ne
  unfold frame offset
  congr 2
  omega

def Covers (x : Row) (p h : Nat) : List Nat → Prop
  | [] => True
  | s::ss => Has s (frame x p h) ∧ Covers (step x) p (h-1) ss

def earlier (h : Nat) : List Nat → List Nat
  | [] => []
  | s::ss =>
    let l := earlier (h-1) ss
    match l with
    | [] => [s]
    | y::_ => (s &&& pull h y)::l

def propagate (h s : Nat) : List Nat → List Nat
  | [] => []
  | y::ss =>
    let z := y &&& push h s
    z::propagate (h-1) z ss

def later (h : Nat) : List Nat → List Nat
  | [] => []
  | s::ss => s::propagate h s ss

def slide (h : Nat) : List Nat → List Nat
  | [] => []
  | s::ss => forget h s :: slide (h-1) ss

def move (h : Nat) (l : List Nat) : Nat → List Nat
  | 0 => l
  | d+1 => move (h+1) (slide h l) d

def sweep (h : Nat) (l : List Nat) := later h (earlier h l)

def search (d h : Nat) (l : List Nat) : Nat → List Nat
  | 0 => sweep h l
  | n+1 => search d (h+d) (move h (sweep h l) d) n

variable {x : Row} {p h d s : Nat} {l : List Nat}

theorem Covers.earlier_ok (a : Covers x p h l) (len : l.length ≤ h+1) :
    Covers x p h (earlier h l) ∧ (earlier h l).length = l.length := by
  induction l generalizing x h with
  | nil => exact ⟨trivial,rfl⟩
  | cons s ss ih =>
    rw [Covers] at a
    simp only [List.length_cons] at len
    obtain ⟨ok,eq⟩ := ih (x:=step x) (h:=h-1) a.2 (by omega)
    rw [earlier]
    cases e : earlier (h-1) ss with
    | nil =>
      rw [e] at eq
      exact ⟨⟨a.1,trivial⟩,congrArg Nat.succ eq⟩
    | cons y ys =>
      rw [e] at ok eq
      rw [Covers] at ok
      have b := pulled (evolves x p h (by simp at eq;omega)) ok.1
      exact ⟨⟨a.1.and b,ok⟩,congrArg Nat.succ eq⟩

theorem Covers.propagate_ok (a : Covers (step x) p (h-1) l)
    (len : l.length ≤ h) (first : Has s (frame x p h)) :
    Covers (step x) p (h-1) (propagate h s l) ∧ (propagate h s l).length = l.length := by
  induction l generalizing x h s with
  | nil => exact ⟨trivial,rfl⟩
  | cons y ys ih =>
    rw [Covers] at a
    simp only [List.length_cons] at len
    have b := a.1.and (pushed (evolves x p h (by omega)) first)
    obtain ⟨ok,eq⟩ := ih (x:=step x) (h:=h-1) a.2 (by omega) b
    exact ⟨⟨b,ok⟩,congrArg Nat.succ eq⟩

theorem Covers.sweep_ok (a : Covers x p h l) (len : l.length ≤ h+1) :
    Covers x p h (sweep h l) ∧ (sweep h l).length = l.length := by
  obtain ⟨b,eq⟩ := a.earlier_ok len
  unfold sweep
  cases e : earlier h l with
  | nil =>
    rw [e] at eq
    exact ⟨trivial,eq⟩
  | cons s ss =>
    rw [e] at b eq
    rw [Covers] at b
    obtain ⟨ok,num⟩ := b.2.propagate_ok (x:=x) (h:=h) (by simp at eq;omega) b.1
    exact ⟨⟨b.1,ok⟩,(congrArg Nat.succ num).trans eq⟩

theorem Covers.slide_ok (a : Covers x p h l) (len : l.length ≤ h+1) :
    Covers x (p+1) (h+1) (slide h l) ∧ (slide h l).length = l.length := by
  induction l generalizing x h with
  | nil => exact ⟨trivial,rfl⟩
  | cons s ss ih =>
    rw [Covers] at a
    have b := loose (slides x p h) a.1
    cases h with
    | zero =>
      have e : ss=[] := by simpa using len
      subst ss;exact ⟨⟨b,trivial⟩,rfl⟩
    | succ h =>
      obtain ⟨ok,eq⟩ := ih (x:=step x) (h:=h) a.2 (by simpa using len)
      exact ⟨⟨b,ok⟩,congrArg Nat.succ eq⟩

theorem Covers.move_ok (a : Covers x p h l) (len : l.length ≤ h+1) (d : Nat) :
    Covers x (p+d) (h+d) (move h l d) ∧ (move h l d).length = l.length := by
  induction d generalizing p h l with
  | zero => exact ⟨a,rfl⟩
  | succ d ih =>
    obtain ⟨b,e⟩ := a.slide_ok len
    obtain ⟨ok,num⟩ := ih b (by omega)
    rw [move,show p+(d+1)=p+1+d by omega,show h+(d+1)=h+1+d by omega]
    exact ⟨ok,num.trans e⟩

theorem Covers.sound (a : Covers x p h l) (len : l.length ≤ h+1)
    (d n : Nat) : (search d h l n).headD 1 ≠ 0 := by
  induction n generalizing p h l with
  | zero =>
    obtain ⟨b,_⟩ := a.sweep_ok len
    rw [search]
    cases e : sweep h l with
    | nil => decide
    | cons s ss =>
      rw [e,Covers] at b
      have first := b.1
      change s≠0
      intro eq
      simp [Has,eq] at first
  | succ n ih =>
    obtain ⟨b,r⟩ := a.sweep_ok len
    obtain ⟨c,t⟩ := b.move_ok (by omega) d
    exact ih c (by omega)

end Rule30.StripBits
