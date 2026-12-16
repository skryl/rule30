import Rule30.BobbinWeftStages

/-! A generated Z or Y carries its distinct fourth cell into
a phase-two write. All earlier appends are shown explicitly. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line tick takeOne table)
open Fifo (phase scan children)
set_option Elab.async false

def done (r : Nat) (l : Word) := bank X (r+1) l++copies Y (r+1)
def remaining (r : Nat) (b : Bool) (v : Word) :=
  false::((if b then Y else Z)++bank Z r v)
def headAt (t i r : Nat) := t+(width i r+5*r+3)
def returnAt (t i r : Nat) := t+(width i r+5*r+1)

variable {x l v : Word} {b : Bool} {t r : Nat}

theorem divided (l v : Word) (b : Bool) (r : Nat) :
    bank Z r (l++b::v)=
      (bank Z r l++copies Y r++[false,false,true])++(b::remaining r b v) := by
  simp only [bank,List.flatMap_append,List.flatMap_cons,lane,List.append_assoc]
  cases b <;> rfl

theorem delivered (l : Word) (r : Nat) :
    children (scan 4 (bank Z r l++copies Y r++[false,false,true])).ones=done r l := by
  have z := joined (expand l r) (stable r)
  rw [scan.append,z.1]
  change children (_++[1])=_
  rw [children,List.flatMap_append,←children,z.2,done,copies.back,List.append_assoc]
  rfl

theorem phaseTwo (t i r : Nat) (e : phase t=4) : phase (headAt t i r)=2 := by
  have h : (t+width i r)%5=4 := congrArg Fin.val (phase4 t r i e)
  apply Fin.ext
  change (t+(width i r+5*r+3))%5=2
  omega

theorem carried (e : phase t=4) (a : line source x t=bank Z r (l++b::v)) :
    line source x (headAt t l.length r)=b::(remaining r b v++done r l) ∧
      line source x (headAt t l.length r+1)=
        (remaining r b v++done r l)++(if b then X else []) := by
  have z := Fifo.sweep (a.trans (divided l v b r))
  rw [e,delivered,List.length_append,List.length_append,length (m:=Z) rfl,
    copies.length,show Y.length=5 from rfl,show [false,false,true].length=3 from rfl,
    ←headAt,List.cons_append] at z
  refine ⟨z,?_⟩
  rw [tick,z,show table source _=Fifo.birth (phase _) from rfl,phaseTwo _ _ _ e]
  cases b <;> simp [takeOne];rfl

theorem readX (a : line source x t=bank X r (l++b::v)) :
    (line source x (returnAt t l.length r)).head?=some b := by
  have p : ∃ y,pair X b=false::b::y := by cases b <;> exact ⟨_,rfl⟩
  obtain ⟨y,z⟩ := p
  have f : bank X r (l++b::v)=(bank X r l++copies Y r++[false])++(b::y++bank X r v) := by
    simp only [bank,List.flatMap_append,List.flatMap_cons,lane,z,List.append_assoc,
      List.cons_append,List.nil_append]
  have g := Fifo.sweep (a.trans f)
  rw [List.length_append,List.length_append,length (m:=X) rfl,copies.length,
    show Y.length=5 from rfl,show [false].length=1 from rfl,←returnAt] at g
  rw [g]
  rfl

def decision (j n i r : Nat) := headAt (atSweep j n r 2) i r
def receipt (j n i r : Nat) := returnAt (start j n (r+1)) i (r+1)

theorem feedback (a : ArrayAt x t (l++b::v)) (r : Nat) :
    let j := decision t (l++b::v).length l.length r
    let k := receipt t (l++b::v).length l.length r
    phase j=2 ∧ line source x j=b::(remaining r b v++done r l) ∧
    line source x (j+1)=(remaining r b v++done r l)++(if b then X else []) ∧
    (line source x k).head?=some b := by
  have e := (stages a r).2.2
  have f := carried e.1 e.2
  exact ⟨phaseTwo _ _ _ e.1,f.1,f.2,readX (repeats a (r+1)).2⟩

theorem ordered (t n i r : Nat) (h : i<n) :
    t+r≤decision t n i r ∧ decision t n i r+1<receipt t n i r ∧
      receipt t n i r<decision t n i (r+1) := by
  have u (s : Nat) : width i s+5*s+5<width n s := by
    have a : block s*(i+1)≤block s*n := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at a
    unfold width block at *
    omega
  have d : t+r≤start t n r := by
    have p := late t r (List.replicate n true) (by simp;omega)
    rwa [List.length_replicate] at p
  have := u r
  have := u (r+1)
  rw [decision,receipt,decision,atSweep,atSweep,headAt,headAt,returnAt,start]
  omega

end Rule30.ForwardLoom.Bobbin.Weft
