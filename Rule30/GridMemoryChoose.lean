import Rule30.GridMemoryGate

/-!
There are odd numbers of both matching and differing switch
assignments whenever at least one switch is free. This permits
any Boolean answer on two fixed distinct records.
-/
namespace Rule30.Grid.Interleaved
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Wire.Head (differs)
open Transit.Integrals (cube)

theorem invert (k : Nat) {r : Nat} (l : 0<r) (f : Digits → Bool) (w : Digits) :
    cube k r (fun u => !f u) w=cube k r f w := by
  cases r with
  | zero => omega
  | succ r =>
    rw [cube,cube]
    apply congrArg (fun g => cube k r g w)
    funext z
    exact (show ∀ a b : Bool,(!a ^^ !b)=(a ^^ b) by decide) _ _

theorem either {f : Digits → Bool} {x z y : Digits} {i r : Nat} (l : 0<r)
    (h : (cube (2*i+1) r f (mix x y) ^^ cube (2*i+1) r f (mix z y))=true)
    (a : Bool) :
    ∃ v, Allowed y v i (i+r) ∧ (f (mix x v) ^^ f (mix z v))=a := by
  cases a with
  | true =>
    obtain ⟨v,hv,d⟩ := separates h
    exact ⟨v,hv,(show ∀ a b : Bool,a≠b → (a ^^ b)=true by decide) _ _ d⟩
  | false =>
    apply Classical.byContradiction
    intro no
    have e : ∀ v, Allowed y v i (i+r) → f (mix x v)= !f (mix z v) := by
      intro v hv
      exact (show ∀ a b : Bool,(a ^^ b)≠false → a= !b by decide) _ _
        (fun d => no ⟨v,hv,d⟩)
    have g := congr (f:=f) (g:=fun w => !f w) e
    rw [invert _ l] at g
    rw [g,Bool.xor_self] at h
    cases h

theorem difference {m n q t h i : Nat} {x z : Digits} (p : Data) (y : Digits)
    (l : i<n) (d : differs x z i) (date : t=beginTime m+2*n+1+q)
    (e : t+1=2^h) (a : Bool) :
    ∃ v, Allowed y v i n ∧ (raw m p q t x v ^^ raw m p q t z v)=a := by
  obtain ⟨v,g,b⟩ := either (by omega : 0<n-i)
    (contrast p y (by omega : i≤n) d date e) a
  rw [show i+(n-i)=n by omega] at g
  exact ⟨v,g,(show ∀ u v : Bool,(u ^^ v)=(!u ^^ !v) by decide) _ _ |>.trans b⟩

def packed (n : Nat) (x : Digits) (u : Bool) : Digits :=
  fun i => if i<n then x i else if i=n then u else false

def bounded (n : Nat) (y : Digits) := y 0=false ∧ ∀ i>n,y i=false

theorem packed_first {x z : Digits} {i n : Nat} (d : differs x z i) (l : i<n)
    (u : Bool) : differs (packed n x u) (packed n z u) i := by
  constructor
  · simpa [packed,l] using d.1
  intro j k
  simp [packed,show j<n by omega,d.2 _ k]

theorem terminal (m : Nat) (p : Data) (n : Nat) (x y : Digits)
    {q t : Nat} (date : t=beginTime m+2*n+1+q) :
    raw m p q t (packed n x true) y= !raw m p q t (packed n x false) y := by
  have d : differs (packed n x true) (packed n x false) n := by
    refine ⟨by simp [packed],?_⟩
    intro i l
    simp [packed,l]
  have a := (Wire.Beat.difference (Wire.Stream.tail m p (first d y))).after t
  rw [show -↑(beginTime m+(2*n+1))+↑t=(↑q:Int) by omega] at a
  exact (show ∀ u v : Bool,u≠v → u= !v by decide) _ _ a.1

/-- The same finite switches and the same final bit work for both
records. Raw site q itself supplies each requested answer. -/
theorem choose {m n q t h : Nat} {x z : Digits} (p : Data)
    (d : ¬Product.Same x z n) (date : t=beginTime m+2*n+1+q)
    (e : t+1=2^h) (a b : Bool) :
    ∃ y u, bounded n y ∧ raw m p q t (packed n x u) y=a ∧
      raw m p q t (packed n z u) y=b := by
  obtain ⟨i,l,f⟩ := earliest d
  obtain ⟨y,g,v⟩ := difference p (fun _ => false) l
    (packed_first f l false) date e (a ^^ b)
  have w : bounded n y := ⟨g _ (by omega),fun i r => g _ (by omega)⟩
  by_cases c : raw m p q t (packed n x false) y=a
  · exact ⟨y,false,w,c,(show ∀ u v a b : Bool,u=a → (u ^^ v)=(a ^^ b) → v=b
      by decide) _ _ _ _ c v⟩
  refine ⟨y,true,w,?_⟩
  rw [terminal _ _ _ _ _ date,terminal _ _ _ _ _ date]
  exact (show ∀ u v a b : Bool,u≠a → (u ^^ v)=(a ^^ b) → (!u)=a ∧ (!v)=b
    by decide) _ _ _ _ c v

end Rule30.Grid.Interleaved
