import Rule30.PentaSlantFaultSweep

/-! The edited high is an actual generated head in the running source.
Its phase, pointer and every remaining tape entry are preserved. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word line config cursor)
set_option Elab.async false

def erased (w : Word) (k : Nat) :=
  ∃ p v,config source w k=⟨p,true::v⟩ ∧
    Halts CTS.next CTS.halted (⟨p,false::v⟩ : CTS.Config source)

theorem align (w : Word) (k l : Nat) (h : phase k=phase l) :
    highs k w=highs l w := by
  induction w generalizing k l with
  | nil => rfl
  | cons b w ih => rw [highs,highs,h,ih (k+1) (l+1) (by rw [later,later,h])]

theorem modified (w : Word) (n k : Nat) (l : phase k=false)
    (a : Present w k false (runs false (n+2) (n+2))) (r : Word)
    (g : tape w k=true::false::false::true::r) :
    erased w (k+3) := by
  let f := true::false::false::false::r
  have e : Present f 0 false (false::runs false n (n+2)) := by
    have p := a.1
    have q := a.2
    rw [g] at p q
    change phase (0+f.length)=false ∧ highs 0 f=_
    constructor
    · change phase (0+(r.length+4))=false
      rw [phase,decide_eq_false]
      simp only [List.length_cons,phase,decide_eq_false_iff_not] at p l
      omega
    rw [align f 0 k (show phase 0=phase k from l.symm)]
    have s : runs false (n+2) (n+2)=false::true::runs false n (n+2) := by
      rw [runs,runs,alt,alt]
      have u : phase (n+2)=phase n := by rw [later,later];simp
      simp [opposite,u]
    rw [s] at q
    simp only [highs,if_true,Bool.false_eq_true,if_false,later,l,Bool.not_false,
      Bool.not_true,List.cons.injEq,true_and] at q
    simp only [f,highs,if_true,Bool.false_eq_true,if_false,l,q]
  have f3 : tape f 3=false::(r++[true,false]) := by rfl
  have d : Halts CTS.next CTS.halted (config source f 3) := by
    obtain ⟨i,m⟩ := gone _ _ e
    have z : 3≤i := by
      apply Nat.le_of_not_gt
      intro h
      exact Veil.earlier_live _ _ _ (by rw [f3];simp : tape f 3≠[]) _ h m
    refine ⟨i-3,?_⟩
    rw [config,←Rotor.Front.Pair.Compass.Triad.iterateAdd,Nat.add_sub_of_le z]
    exact m
  have t : tape w (k+3)=true::(r++[true,false]) := by
    have u := block w k [true,false,false] (true::r) g
    rw [highs,l] at u
    exact u
  have alive : tape w (k+3)≠[] := by rw [t];simp
  have p := HiddenTile.Ivy.Fifo.phase alive
  have y : cursor source (k+3)=⟨1,by decide⟩ := by
    apply Fin.ext
    change (k+3)%2=1
    rw [phase,decide_eq_false_iff_not] at l
    omega
  rw [y] at p
  have f_eq : config source f 3=⟨⟨1,by decide⟩,false::(r++[true,false])⟩ := by
    have z : (config source f 3).phase=⟨1,by decide⟩ :=
      HiddenTile.Ivy.Fifo.phase (by rw [f3];simp : tape f 3≠[])
    change (config source f 3).tape=_ at f3
    generalize config source f 3=c at z f3 ⊢
    cases c with
    | mk p' y => dsimp only at z f3;rw [z,f3]
  rw [f_eq] at d
  refine ⟨⟨1,by decide⟩,r++[true,false],?_,d⟩
  change (config source w (k+3)).tape=_ at t
  generalize config source w (k+3)=c at p t ⊢
  cases c with
  | mk p' z => dsimp only at p t;rw [p,t]

theorem secondHigh (u v : Word) (g : u.count true=v.count true)
    (l : 2≤u.count true) : erased (input u v) ((input u v).length+3) := by
  let n := u.count true-2
  have p : u.count true=n+2 := by unfold n;omega
  have h := (initial u v).next (move _ _ _)
  rw [Nat.zero_add,show tape (input u v) 0=input u v by rfl,←g,
    show left false (2*u.count true)=n+2 by unfold left kept;simp;omega,
    show right false (2*u.count true) (2*u.count true)=n+2 by
      simp [right,opposite,phase,kept];omega,
    show first false (2*u.count true) (2*u.count true)=false by simp [first,phase],
    show phase (n+2+(n+2))=false by exact decide_eq_false (by omega)] at h
  apply modified _ n _ (by rw [size];exact decide_eq_false (by omega)) h
    (false::false::(produced (alt false (2*n))++words true v))
  rw [generated,words,p,show 2*(n+2)=2*n+4 by omega]
  rfl

end Rule30.Penta.Slant
