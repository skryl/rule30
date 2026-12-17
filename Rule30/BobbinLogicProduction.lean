import Rule30.BobbinLogicOverlap

/-! The first generated record in a phase-four sweep is a marker.
While it still has a long unread tape before it, two occurrences of
the same format bound the total weight of the intervening writes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def width (c : Layout) := (Burst.mark c false).length
def word (c : Layout) (u : Word) := c.code (Weave.input u)
def produced (P : Word) (b : Bool) := if b then Shape.long P else first false
def batch (P u : Word) := u.flatMap (produced P)
def weight (P u : Word) := (u.flatMap (emit P)).length

theorem positive (c : Layout) (e : c.distinct) : 0<width c := by
  apply Nat.pos_of_ne_zero
  intro h
  exact Burst.apart c e ((List.eq_nil_of_length_eq_zero h).trans
    (List.eq_nil_of_length_eq_zero ((Burst.equal c).symm.trans h)).symm)

theorem letter (c : Layout) (b : Bool) : (Burst.mark c b).length=width c := by
  cases b
  · rfl
  exact (Burst.equal c).symm

theorem record (c : Layout) (b : Bool) : (c.code (Shape.bit b)).length=width c := by
  cases b <;> simp [Shape.bit,width,Burst.mark,Weave.letter,Layout.code] <;> omega

theorem word_length (c : Layout) (u : Word) : (word c u).length=u.length*width c := by
  induction u with
  | nil => simp [word,Weave.input,Layout.code]
  | cons b u ih =>
    have e : word c (b::u)=Burst.mark c b++word c u :=
      Layout.join c (Weave.letter b) (Weave.input u)
    rw [e,List.length_append,letter,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem weight_add (P u v : Word) : weight P (u++v)=weight P u+weight P v := by
  rw [weight,List.flatMap_append,List.length_append];rfl

theorem light (P : Word) (b : Bool) : weight P [b]≤P.length+1 := by
  cases b <;> simp [weight,emit]

theorem batch_add (P u v : Word) : batch P (u++v)=batch P u++batch P v := List.flatMap_append

theorem marked (P u : Word) (p : P≠[]) (l : u≠[]) :
    ∃b t,batch P u=Shape.bit b++t := by
  obtain ⟨a,y,rfl⟩ := List.exists_cons_of_ne_nil l
  cases a
  · exact ⟨false,[false,false,false,false]++batch P y,rfl⟩
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil p
  exact ⟨b,Shape.long t++batch (b::t) y,by
    simp only [batch,List.flatMap_cons,produced,if_true,Shape.long,List.append_assoc]⟩

theorem write_length (c : Layout) (P u : Word) :
    weight P u*width c≤(c.code (batch P u)).length := by
  induction u with
  | nil => simp [weight]
  | cons b u ih =>
    rw [show b::u=[b]++u from rfl,weight_add,Nat.add_mul,batch_add,Layout.join,
      List.length_append]
    apply Nat.add_le_add _ ih
    simp only [batch,List.flatMap_singleton,weight]
    cases b
    · rw [show (emit P false).length=1 by rfl,Nat.one_mul]
      change width c≤(c.code (Shape.bit false++[false,false,false,false])).length
      rw [Layout.join,List.length_append,record]
      omega
    exact Burst.production c P

theorem command (P t : Word) (b : Bool) :
    iterateSource CTS.next (Burst.field P (Weave.letter b++t)) 8 =
      Burst.field P (t++produced P b) := by
  cases b
  · simp [iterateSource,Burst.field,CTS.next,Weave.letter,Weave.slot]
    exact ⟨Fin.ext (by change 12%8=4;decide),rfl⟩
  exact Burst.one P t

def state (P u t : Word) := Burst.field P (Weave.input u++t)

theorem segment (P u v t : Word) :
    iterateSource CTS.next (state P (u++v) t) (8*u.length)=state P v (t++batch P u) := by
  induction u generalizing t with
  | nil => simp [iterateSource,batch]
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (8*_ ) 8,Code.plus]
    have e : state P (b::u++v) t=Burst.field P (Weave.letter b++(Weave.input (u++v)++t)) := by
      rw [state,Weave.input,List.cons_append,List.flatMap_cons,List.append_assoc];rfl
    rw [e,command,List.append_assoc,←state,ih,List.append_assoc]
    rfl

/-- When the newly written marker remains at least k letters from the
head in the second configuration, no more than the entire coded prefix
could have been removed. -/
theorem spare (c : Layout) (u v : Word) (b : Bool) (t r : Word)
    (k : Nat) (e : c.distinct) (l : k≤v.length)
    (hit : Shift (c.load (Weave.input (u++v)++(Shape.bit b++t))).ones
      (c.load (Weave.input v++(Shape.bit b++r))).ones k) :
    k≤u.length*width c := by
  apply Nat.le_of_not_gt
  intro bad
  let d := k-u.length*width c
  have big : 0<d := by unfold d;omega
  have le : d≤v.length := by unfold d;omega
  let m := v.length-d
  let front := v.take m
  let back := v.drop m
  have join : v=front++back := (List.take_append_drop m v).symm
  have length : back.length=d := by rw [show back=v.drop m from rfl,List.length_drop];unfold m;omega
  have diff : (word c back).take (c.code (Shape.bit b)).length≠c.code (Shape.bit b) := by
    obtain ⟨a,w,h⟩ := List.exists_cons_of_ne_nil
      (show back≠[] from List.length_pos_iff.mp (length.symm ▸ big))
    rw [h,show word c (a::w)=Burst.mark c a++word c w from
      Layout.join c (Weave.letter a) (Weave.input w),
      List.take_left' ((letter c a).trans (record c b).symm)]
    exact different _ e _ _
  rw [join] at hit
  apply overlap (c.left++word c u++word c front) (c.left++word c front)
    (word c back) (c.code (Shape.bit b)) (c.code t++c.right) (c.code r++c.right)
    k d big (by rw [word_length,length,record]) diff
    (by simp only [List.length_append,word_length];unfold d;omega)
  simpa only [Layout.load,word,Weave.input,List.flatMap_append,Layout.join,List.append_assoc]
    using hit

theorem charge (c : Layout) (P u v t : Word) (k : Nat) (e : c.distinct)
    (mark : ∃b r,t=Shape.bit b++r) (l : k≤v.length)
    (hit : Shift (c.load (state P (u++v) t).tape).ones
      (c.load (state P v (t++batch P u)).tape).ones k) :
    weight P u≤2*u.length := by
  obtain ⟨b,r,rfl⟩ := mark
  have h := hit.long
  have m : k≤u.length*width c := by
    apply spare c u v b r (r++batch P u) k e l
    simpa only [state,Burst.field,List.append_assoc] using hit
  have a : (c.code (Weave.input u)).length=u.length*width c := word_length _ _
  have j : Weave.input (u++v)=Weave.input u++Weave.input v := List.flatMap_append
  simp only [Layout.load,state,Burst.field,j,Layout.join,List.length_append,a] at h
  have g := write_length c P u
  apply Nat.le_of_not_gt
  intro large
  have q := Nat.mul_lt_mul_of_pos_right large (positive c e)
  rw [Nat.mul_assoc 2] at q
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
