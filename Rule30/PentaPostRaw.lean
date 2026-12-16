import Rule30.PentaPostReader

/-! Remove the XOR output restriction when the reader begins
in the same state on all inputs of the same length. Every raw
prefix has two extensions at the next payload position. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false
variable {c : CTS.Program} {m d : Nat} {x y : List Bool}

def Uniform (b : Reader c m) := ∀x y:List Bool,x.length=y.length → b.code x 0=b.code y 0

theorem before (b : Reader c m) (u : Uniform b) (s : x.length=y.length)
    (q : ∀i<d,trace (seed c x) i=trace (seed c y) i) : b.code x d=b.code y d := by
  induction d with
  | zero => exact u _ _ s
  | succ d ih => exact b.step s (ih (fun i l => q i (by omega))) (q d (by omega))

theorem common (s : x.length=y.length) (l : d<start c x.length) :
    trace (seed c x) d=trace (seed c y) d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have f := fixed c s l
    rw [←word_at (clear c x),←word_at (clear c y),word,word,read,read,
      causal (q':=trace (seed c y)) (fun i h => ih i h (by omega)),Bool.xor_left_inj] at f
    exact f

theorem branch (h : Inside c x d) (a : Bool) :
    ∃y : List Bool,x.length=y.length ∧
      (∀i<d,trace (seed c x) i=trace (seed c y) i) ∧ trace (seed c y) d=a := by
  let z : Signal := fun i => if i=d then a else trace (seed c x) i
  obtain ⟨y,e,g⟩ := free c z x.length
  refine ⟨y,e.symm,?_,by rw [g d h.1 h.2];exact if_pos rfl⟩
  intro i l
  by_cases b : i<start c x.length
  · exact common e.symm b
  rw [g i (by omega) (Nat.lt_trans l h.2)]
  exact (if_neg (Nat.ne_of_lt l)).symm

theorem decode (cut T : Nat) (b : Reader c m) (u : Uniform b)
    (out : Nat → Nat → Nat → Bool → Bool) :
    ¬∀x,∀d≥cut, Inside c x d →
      out x.length d (b.code x d) (trace (seed c x) d)=read (trace (seed c x)) d T := by
  intro h
  apply inverse cut T b (fun n d s => out n d s false)
  intro x d l a
  obtain ⟨y,e,g,w⟩ := branch a false
  have z := h y d l (by unfold Inside;rw [←e];exact a)
  rw [w,read,w,Bool.false_xor,←e,←before b u e g,←causal g] at z
  rw [z,read]

theorem payload (cut : Nat) (b : Reader c m) (u : Uniform b)
    (out : Nat → Nat → Nat → Bool → Bool) :
    ¬∀x,∀d≥cut, ∀h : Inside c x d,
      out x.length d (b.code x d) (trace (seed c x) d)=
        x[stop c x.length-1-d]'(by unfold Inside at h;unfold stop at *;omega) := by
  intro h
  apply decode cut 0 b u out
  intro x d l a
  have w := h x d l a
  have v := a.2
  have y := a.1
  unfold start at y
  have t := bounds c x.length
  rw [←word,word_at (clear _ _),middle c (by omega) a.2,
    List.getElem_append_left (by omega),w]
  congr 1 <;> omega

theorem exposures (cut : Nat) (b : Reader c m) (u : Uniform b)
    (out : Nat → Nat → Nat → Bool → Bool) :
    ¬∀x,∀d≥cut, Inside c x d →
      out x.length d (b.code x d) (trace (seed c x) d)=
        Path.trace (seed c x) (Path.begin d+1) := by
  intro h
  apply decode (cut+2) 1 b u out
  intro x d l a
  rw [h x d (by omega) a,base_site (by omega) (clear _ _)]

end Rule30.Penta.Post.Literal
