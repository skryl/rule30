import Rule30.TrackSnapshotLimitTable

/-! Two genuine inputs of the fixed eight-phase compiler. In
Dudenhefner's Example 3, X = 0 loops and X = 1 halts. Choosing the
same Y gives arbitrarily long common prefixes, even as a proportion
of the longer tape. The universal interpreter represents its argument
by a bit-reversed marker. Odd arguments put it in the upper half. -/
namespace Rule30.TrackSnapshotLimit.Tape
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1500000

def half (x : Nat) := 2^x.log2

def front {Q : Type} (q : Q) (n : Nat) :=
  (Weave.Index.array n fun i => fresh q false (decide (i=0)) (decide (i=0)) false).map
    Small.shrink

theorem commonCells {Q : Type} (q : Q) (x n : Nat) (odd : x%2=1) (l : n≤half x) :
    front q n <+: Small.input ⟨q,x,0⟩ := by
  have hi : half x≤address x.log2 x := by
    rw [Weave.Counter.address,Weave.Index.reverse,odd,Nat.mul_one]
    exact Nat.le_add_left _ _
  have lo : address x.log2 0=0 :=
    (Weave.Index.zero _ _ (Nat.two_pow_pos _)).mpr rfl
  have g : Weave.Index.array n (origin ⟨q,x,0⟩ x.log2)=
      Weave.Index.array n (fun i => fresh q false (decide (i=0)) (decide (i=0)) false) := by
    apply Weave.Index.array_ext
    intro i b
    unfold half at *
    simp only [origin,label,lo,decide_eq_false (show i≠address x.log2 x by omega),
      decide_eq_false (show i≠2^x.log2 by omega)]
  rw [front,Small.input]
  apply List.IsPrefix.map
  rw [compact,encode,pack,show level (⟨q,x,0⟩ : Two.Config Q)=x.log2 by
    simp [level],←g]
  have z : n≤width x.log2 := by rw [Weave.Counter.width,Nat.pow_succ];unfold half at l;omega
  rw [show width x.log2=n+(width x.log2-n) by omega]
  simp only [Weave.Index.array,List.range_add,List.map_append]
  exact ⟨_,rfl⟩

variable {α : Type} (a : Alphabet α) (c : Controller α)

def header (w : List α) := Weave.input (a.raw c (mark true w))

theorem headerPrefix {w u : List α} (h : w <+: u) :
    header a c w <+: Weave.input (a.input c u) := by
  obtain ⟨v,rfl⟩ := h
  cases w with
  | nil => exact ⟨_,rfl⟩
  | cons x w =>
    have e : mark true (x::w++v)=mark true (x::w)++v.map (Sym.cell false) := by
      rw [List.cons_append,mark,mark,List.map_append,List.cons_append]
    unfold header Alphabet.input Alphabet.raw Alphabet.tape Weave.input
    rw [e,List.append_assoc,List.flatMap_append,List.flatMap_append]
    exact ⟨_,rfl⟩

theorem headerLength (w : List α) :
    8*(w.length*(a.size c+16*a.B))≤(header a c w).length := by
  have h := a.tape_length_ge c (a.program c) (mark true w)
    (by cases w <;> simp [mark])
  have z : (mark true w).length=w.length := by cases w <;> simp [mark]
  rw [a.program_length c,z] at h
  rw [header,Weave.length]
  exact Nat.mul_le_mul_left _ h

theorem lengths {w u v : List α} (g : 2*(u.length+1)<v.length+1)
    (f : v.length+1≤44*w.length) :
    (Weave.input (a.input c u)).length<(Weave.input (a.input c v)).length ∧
    (Weave.input (a.input c v)).length≤55*(header a c w).length := by
  have pos := a.size_pos c
  constructor
  · apply Nat.lt_of_le_of_lt (a.literal_bound c u)
    apply Nat.lt_of_lt_of_le _ (a.literal_lower c v)
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (u.length+1)
      (show a.size c+20*a.B≤2*(a.size c+16*a.B) by omega))
    rw [←Nat.mul_assoc,Nat.mul_comm (u.length+1)]
    exact Nat.mul_lt_mul_of_pos_right g (by omega)
  apply Nat.le_trans (a.literal_bound c v)
  apply Nat.le_trans _ (Nat.mul_le_mul_left 55 (headerLength a c w))
  apply Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ f))
  calc
    _ = 8*(w.length*(44*(a.size c+20*a.B))) := by ac_rfl
    _ ≤ 8*(w.length*(55*(a.size c+16*a.B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ac_rfl

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (q : Fin m)

def wire (x : Nat) := Binary.input p ⟨q,x,0⟩

theorem paired (x : Nat) (odd : x%2=1) :
    ∃ z u v : List Bool, wire p q x=z++u ∧ wire p q (11*x)=z++v ∧
      half x≤z.length ∧ u.length<v.length ∧ (wire p q (11*x)).length≤55*z.length := by
  let a := Small.symbols m
  let c := Small.machine p
  let w := front q (half x)
  let z := header a c w
  have positive : 0<x := by omega
  have less : x<2*half x := by
    unfold half
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.lt_log2_self
  have wide : half x≤half (11*x) := by
    unfold half
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (by omega : 11*x≠0)).mpr
      (Nat.le_trans ((Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl _)) (by omega)))
  have l : z <+: wire p q x :=
    headerPrefix a c (commonCells q x _ odd (Nat.le_refl _))
  have r : z <+: wire p q (11*x) :=
    headerPrefix a c (commonCells q (11*x) _ (by omega) wide)
  obtain ⟨u,eu⟩ := l
  obtain ⟨v,ev⟩ := r
  have len : w.length=half x := by rw [show w=front q (half x) from rfl,front,
    List.length_map,Weave.Index.array_length]
  have h : half x≤z.length := by
    rw [←len]
    apply Nat.le_trans _ (headerLength a c w)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by have := a.size_pos c;omega))
      (Nat.le_mul_of_pos_left _ (by decide))
  let X := Small.input (⟨q,x,0⟩ : Two.Config (Fin m))
  let Y := Small.input (⟨q,11*x,0⟩ : Two.Config (Fin m))
  have xx : X.length≤2*x := by
    have f := Small.smallInput (⟨q,x,0⟩ : Two.Config (Fin m))
    simp only at f
    exact Nat.le_trans f (by omega)
  have yy : Y.length≤2*(11*x) := by
    have f := Small.smallInput (⟨q,11*x,0⟩ : Two.Config (Fin m))
    simp only at f
    exact Nat.le_trans f (by omega)
  have lower : 11*x<Y.length := by
    unfold Y Small.input compact
    rw [List.length_map,Weave.Counter.length]
    exact (fits_compact (⟨q,11*x,0⟩ : Two.Config (Fin m))).1
  obtain ⟨g,b⟩ := lengths a c (u:=X) (v:=Y) (w:=w) (by omega) (by omega)
  change (wire p q x).length<(wire p q (11*x)).length at g
  rw [←eu,←ev,List.length_append,List.length_append] at g
  exact ⟨z,u,v,eu.symm,ev.symm,h,by omega,b⟩

def number (x y : Nat) := Universal.number (Two.CM.program Two.CM.example3)
  (Two.CM.start Two.CM.example3 ⟨0,x,y⟩)

def input (x y : Nat) := Fixed.input (Two.CM.program Two.CM.example3)
  (Two.CM.start Two.CM.example3 ⟨0,x,y⟩)

theorem argument (y : Nat) :
    (number 0 y)%2=1 ∧ number 1 y=11*number 0 y ∧ 2^y≤half (number 0 y) := by
  have pow (a n : Nat) (h : a%2=1) : (a^n)%2=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]
  let r := Universal.data (Two.CM.program Two.CM.example3)
  have z : number 0 y=7^r*13^y := by
    change Universal.pack r 0 y 0 0 0=_
    simp [Universal.pack]
  have e : number 1 y=11*number 0 y := Universal.X r 0 y 0 0 0
  rw [z] at *
  refine ⟨?_,e,?_⟩
  · rw [Nat.mul_mod,pow _ _ (by decide),pow _ _ (by decide)]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_log2 (Nat.ne_of_gt
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))).mpr
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤13) y)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem compiled (y : Nat) :
    ∃ z u v : List Bool, input 0 y=z++u ∧ input 1 y=z++v ∧
      2^y≤z.length ∧ u.length<v.length ∧ (input 1 y).length≤55*z.length := by
  obtain ⟨a,b,c⟩ := argument y
  obtain ⟨z,u,v,l,r,w,e,f⟩ := paired Universal.program Universal.entry (number 0 y) a
  rw [←b] at r f
  exact ⟨z,u,v,l,r,Nat.le_trans c w,e,f⟩

end Rule30.TrackSnapshotLimit.Tape
