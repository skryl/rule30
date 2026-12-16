import Rule30.ForwardLoomBobbinFibreCut

/-! The conditional Fibonacci growth and the obstruction refer to
the actual two successive generations of one FIFO. A short prefix
does buy one such pair. It is consumed by the second generation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Fibre

def issue (s : Digit) (w : Tape) : Point := (s,(send s w).write)
def image (b : Bool) (v : Tape) := v.flatMap (emit (target b))

theorem sendLetters (b : Bool) (v : Tape) (h : v.all (letters b)=true) :
    (send (target b).1 v).write=(target b).1 := by
  exact congrArg Prod.fst (word b v h).1

theorem two (s : Digit) (w : Tape) :
    turns ⟨s,w⟩ 2=⟨(finish (issue s w) w).2,output (issue s w) w⟩ := rfl

theorem noncopy (b : Bool) (p : Point) (w v : Tape)
    (l : v.all (letters b)=true) (q : p≠target b)
    (a : finish p w=target b) (e : (target b).1=p.2) :
    let y := output p w
    turns ⟨p.1,w++v⟩ 2=⟨(target b).2,y++image b v⟩ ∧
    ∀u z,y≠u++w++z := by
  have c : (send p.1 w).write=(target b).1 := congrArg Prod.fst a
  have k : issue p.1 (w++v)=p := by
    rw [issue,send.append,pre,c,sendLetters b v l,e]
  have t : finish p (w++v)=target b := by
    apply pack
    rw [unpack,Action.append,←unpack,a,←unpack,(word b _ l).1]
  constructor
  · rw [two,k,t,output,Action.below.product,←unpack,a]
    exact congrArg (fun z => State.mk _ (output p w++z)) (word b v l).2
  intro u z f
  exact q (obstruction b p w u z f a)

def primer : Tape := [0,0,0,0,3]
def reserve : Tape := [1,1,1,1,2]
def binary (v : Tape) := v.all (fun d=>d==0 || d==1)

theorem single (v : Tape) (h : v.all (letters true)=true) :
    turns ⟨3,primer++v⟩ 2=⟨3,image true v⟩ :=
  (noncopy true (3,4) primer v h (by decide) rfl rfl).1

theorem twice (v : Tape) (h : binary v=true) :
    turns ⟨3,primer++reserve++v⟩ 4=⟨3,image true (image true v)⟩ := by
  have a : v.all (letters true)=true := by
    rw [List.all_eq_true]
    intro d l
    exact (by decide : ∀d : Digit,(d==0 || d==1)=true → letters true d=true) d
      (List.all_eq_true.mp h d l)
  have j : (image true v).all (letters true)=true := by
    clear a
    induction v with
    | nil => rfl
    | cons b v ih =>
      rw [binary,List.all_cons,Bool.and_eq_true] at h
      rw [image,List.flatMap_cons,List.all_append,←image,ih h.2]
      exact (by decide : ∀d : Digit,(d==0 || d==1)=true →
        ((emit (target true) d).all (letters true) && true)=true) _ h.1
  change turns _ (2+2)=_
  rw [turns.add,
      (noncopy true (3,4) (primer++reserve) v a (by decide) rfl rfl).1,
      show output (3,4) (primer++reserve)=primer by rfl]
  exact single _ j

def install (v : Tape) := load (steer 1 3 (primer++reserve++v))

theorem literal (v : Tape) (h : binary v=true) :
    read (install v) (stamp (install v) 6)=⟨3,image true (image true v)⟩ := by
  rw [exact,install]
  change turns _ (2+4)=_
  rw [turns.add,transduction,chosen,twice v h]

end Rule30.ForwardLoom.Bobbin.Fifo.Fibre
