import Rule30.BobbinLogicBranchCompile

/-! Two arbitrary distinct entering cursors admit two independent programs
for all their continuations. Their finite depth is common and arbitrary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act)
set_option Elab.async false

def load (f : Digit → Digit) (i : Digit) := sum f+f (i-1)-f i

def Fits (f : Digit → Digit) (i : Digit) (u : Tape) :=
  f i=jump u ∧ load f i=weight u

def Responds (n : Nat) (s i : Digit) (u w : Tape) :=
  ∀t : Tape,t.length=n → act w (i::t)=(i+s)::act u t

theorem standard.spec (d m : Digit) : jump (standard d m)=d ∧ weight (standard d m)=m := by
  decide +revert +kernel

def fill (i j : Digit) (u v : Tape) (f : Digit → Digit) (k : Digit) :=
  if k=i then u else if k=j then v else standard (f k) (load f k)

theorem fill.spec {i j : Digit} {u v : Tape} {f : Digit → Digit}
    (a : Fits f i u) (b : Fits f j v) (k : Digit) : Fits f k (fill i j u v f k) := by
  unfold fill
  split
  · subst k;exact a
  split
  · subst k;exact b
  exact ⟨(standard.spec ..).1.symm,(standard.spec ..).2.symm⟩

theorem fill.compatible {i j : Digit} {u v : Tape} {f : Digit → Digit}
    (a : Fits f i u) (b : Fits f j v) : Compatible (fill i j u v f) := by
  have e : shifts (fill i j u v f)=f := funext (fun k => (spec a b k).1.symm)
  intro k
  rw [e]
  exact (spec a b k).2.symm

def pack (a b c e s : Digit) (i : Digit) : Digit :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => (s-e)-(a+b+c)
  | _ => e

theorem pack.sum (a b c e s : Digit) : Branch.sum (pack a b c e s)=s := by
  change a+b+c+((s-e)-(a+b+c))+e=s
  rw [(show ∀x y : Digit,x+(y-x)=y by decide),
      (show ∀x y : Digit,x-y+y=x by decide)]

theorem adjacent (u v : Tape) : ∃f,Fits f 0 u ∧ Fits f 1 v := by
  let s := weight v+jump v-jump u
  let e := weight u+jump u-s
  let f := pack (jump u) (jump v) 0 e s
  refine ⟨f,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · rw [load,show f=_ from rfl,pack.sum]
    change s+e-jump u=weight u
    exact (show ∀x y z : Digit,x+(y+z-x)-z=y by decide) _ _ _
  · rw [load,show f=_ from rfl,pack.sum]
    change s+jump u-jump v=weight v
    exact (show ∀x y z : Digit,x+y-z+z-y=x by decide) _ _ _

theorem separate (u v : Tape) : ∃f,Fits f 0 u ∧ Fits f 2 v := by
  let f := pack (jump u) (weight v+jump v) (jump v) (weight u+jump u) 0
  refine ⟨f,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · rw [load,show f=_ from rfl,pack.sum]
    exact (show ∀x y : Digit,0+(x+y)-y=x by decide) (weight u) (jump u)
  · rw [load,show f=_ from rfl,pack.sum]
    exact (show ∀x y : Digit,0+(x+y)-y=x by decide) (weight v) (jump v)

def roll (i : Digit) (f : Digit → Digit) (j : Digit) := f (j-i)

theorem roll.one (f : Digit → Digit) : sum (roll 1 f)=sum f := by
  change f 4+f 0+f 1+f 2+f 3=f 0+f 1+f 2+f 3+f 4
  have a (x y z : Digit) : x+y+z=x+(y+z) := by decide +revert
  rw [a (f 4),a (f 4),a (f 4)]
  exact (show ∀x y : Digit,x+y=y+x by decide) _ _

theorem roll.sum (i : Digit) (f : Digit → Digit) : Branch.sum (roll i f)=Branch.sum f := by
  have e (j : Digit) : Branch.sum (roll (j+1) f)=Branch.sum (roll j f) := by
    have d : roll (j+1) f=roll 1 (roll j f) := by
      funext k
      simp only [roll,(show ∀a b : Digit,a-(b+1)=a-1-b by decide)]
    rw [d,roll.one]
  have z : Branch.sum (roll 0 f)=Branch.sum f := by
    rw [show roll 0 f=f from funext (fun k => congrArg f ((show ∀x : Digit,x-0=x by decide) k))]
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact z
  · exact (e 0).trans z
  · exact (e 1).trans ((e 0).trans z)
  · exact (e 2).trans ((e 1).trans ((e 0).trans z))
  · exact (e 3).trans ((e 2).trans ((e 1).trans ((e 0).trans z)))

theorem Fits.rollBy {i j : Digit} {u : Tape} {f : Digit → Digit} (a : Fits f j u)
    (k : Digit) (e : i-k=j) : Fits (roll k f) i u := by
  unfold Fits load
  rw [roll.sum]
  simp only [roll,(show ∀x y : Digit,x-1-y=x-y-1 by decide),e]
  exact a

theorem pairFits (i j : Digit) (u v : Tape) (ne : i≠j) :
    ∃f,Fits f i u ∧ Fits f j v := by
  have e (x : Digit) : x-x=0 := by decide +revert
  have a : j-i=1 ∨ j-i=2 ∨ i-j=1 ∨ i-j=2 :=
    (show ∀x y : Digit,x≠y → y-x=1 ∨ y-x=2 ∨ x-y=1 ∨ x-y=2 by decide) i j ne
  rcases a with d|d|d|d
  · obtain ⟨f,x,y⟩ := adjacent u v
    exact ⟨_,x.rollBy i (e _),y.rollBy i d⟩
  · obtain ⟨f,x,y⟩ := separate u v
    exact ⟨_,x.rollBy i (e _),y.rollBy i d⟩
  · obtain ⟨f,x,y⟩ := adjacent v u
    exact ⟨_,y.rollBy j d,x.rollBy j (e _)⟩
  · obtain ⟨f,x,y⟩ := separate v u
    exact ⟨_,y.rollBy j d,x.rollBy j (e _)⟩

theorem pair (n : Nat) (s i j : Digit) (ne : i≠j) (u v : Tape) :
    ∃w,Responds n s i u w ∧ Responds n s j v w := by
  obtain ⟨f,a,b⟩ := pairFits i j u v ne
  obtain ⟨w,h⟩ := compile n s _ (fill.compatible a b)
  exact ⟨w,by simpa only [Responds,fill,if_pos rfl] using h i,
    by simpa only [Responds,fill,if_neg (Ne.symm ne),if_pos rfl] using h j⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
