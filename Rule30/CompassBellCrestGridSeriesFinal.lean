import Rule30.CompassBellCrestGridSeriesFrame

/-!
At the common comparison pass, each false stage contributes
its full fixed number of commands, and the first true stage
marks on its sixteenth command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

inductive Earliest : List Input → Nat → Prop
  | now {a us} (p : Input.hit a) : Earliest (a::us) 0
  | later {a us i} (p : ¬Input.hit a) (e : Earliest us i) : Earliest (a::us) (i+1)

def Dark (us : List Input) := ∀ a∈us,¬a.hit
def Cut (w : Word) (i : Nat) :=
  ∃ u v z,w=u++true::v ∧ u.length=i ∧ Block start target.mark u z

variable {a : Input} {us : List Input} {h i : Nat} {u v z : Word}

theorem Cut.first (c : Cut u i) : First u i := by
  obtain ⟨w,x,_,rfl,rfl,b⟩ := c
  exact Chain.last target start w x b.2.1 b.1

theorem Cut.append (c : Cut u i) (v : Word) : Cut (u++v) i := by
  obtain ⟨w,x,y,rfl,rfl,b⟩ := c
  exact ⟨w,x++v,y,by rw [List.append_assoc];rfl,rfl,b⟩

theorem Cut.prepend (c : Cut u i) (k : Block start start v z) :
    Cut (v++u) (v.length+i) := by
  obtain ⟨w,x,y,rfl,rfl,b⟩ := c
  exact ⟨v++w,x,z++y,by rw [List.append_assoc],List.length_append,k.append b⟩

theorem hot (p : a.hit) : Cut (tile a 0 a.h) 15 := by
  have g := a.projected
  rw [if_pos p] at g
  obtain ⟨w,y⟩ := single _ g
  let v := List.replicate 14 false++w++G++body (expand a.h [true])
  refine ⟨C++[false,false,false],v,[],?_,rfl,by unfold Block;decide +kernel⟩
  simp only [tile,tape,y,v,D,token,Nat.pow_zero,copies,List.append_nil,List.append_assoc]
  rfl

def out (h : Nat) := grow (expand h [true])
def stride (h : Nat) := 43*unit h 0 h

theorem cold (p : ¬a.hit) : Block start start (tile a 0 a.h) (body (out a.h)) := by
  have g := a.projected
  rw [if_neg p] at g
  exact finalStep _ _ g

theorem selected (e : Earliest us i) (g : Uniform us h) :
    Cut (line us 0 h) (stride h*i+15) := by
  induction e with
  | @now a us p =>
    have k := hot p
    rw [g a (by simp)] at k
    rw [Nat.mul_zero,Nat.zero_add]
    exact (k.append (copies _ 42)).append (line us 0 h)
  | @later a us i p d ih =>
    have k := repeated (cold p) 43
    have l := g a (by simp)
    rw [l] at k
    specialize ih (fun b y => g _ (by simp [y]))
    have z := ih.prepend k
    rw [Split.size,tileSize,l] at z
    rw [Nat.mul_succ,show stride h*i+stride h+15=stride h+(stride h*i+15) by omega]
    exact z

theorem allCold (e : Dark us) (g : Uniform us h) :
    Block start start (line us 0 h) (copies (body (out h)) (us.length*43)) := by
  induction us with
  | nil => exact stay _
  | cons a us ih =>
    have k := repeated (cold (e a (by simp))) 43
    rw [g a (by simp)] at k
    specialize ih (fun b y => e _ (by simp [y])) (fun b y => g _ (by simp [y]))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    have z (m n : Nat) (v : Word) : copies v (m+n)=copies v m++copies v n := by
      induction m with
      | zero => rw [Nat.zero_add,copies,List.nil_append]
      | succ m t => rw [Nat.succ_add,copies,copies,t,List.append_assoc]
    rw [z]
    exact k.append ih

theorem bodyCopies (u : Word) (k : Nat) : copies (body u) k=body (copies u k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,copies,ih,body,body,body,List.flatMap_append]

theorem settled (e : Dark us) (g : Uniform us h) (p : 0<us.length) :
    ∃ v,Trip (line us 0 h) (line us 0 h).length (body v) ∧ 0<v.length := by
  have z := allCold e g
  rw [bodyCopies] at z
  exact ⟨_,trip z,by rw [Split.size,out,growth,expanded]
                     exact Nat.mul_pos (by omega) (by have := Nat.two_pow_pos h;simp;omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
