import Rule30.PentaTollSwiftBootSoloAlternating

/-! Two different unary counts at the same phase cannot be stored
only in the firmware or the current pickup. Before the first
differing delimiter, every open turn requires a causal trail from
the finite eastern region to the next differing pickup. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
open Down (q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

variable {x y : Row} {j k a b c : Nat}

theorem read (f : Down.Starts x j a) (i : Nat) (l : i≤a) :
    seen x (j+i)=decide (i<a) := by
  induction a generalizing j i with
  | zero => rw [show i=0 by omega,Nat.add_zero,(Down.empty _ _).mp f];rfl
  | succ a ih =>
    obtain ⟨t,u⟩ := (Down.split _ _ _).mp f
    cases i with
    | zero => rw [Nat.add_zero,t,decide_eq_true (by omega : 0<a+1)]
    | succ i => rw [show j+(i+1)=j+1+i by omega,ih u i (by omega)];simp

theorem Starts.level (f : Starts x j a b) (i : Nat) (l : i≤a+b+3) :
    seen x (j+i)=if i≤a then decide (i<a) else if i=a+1 then false else decide (i<a+b+3) := by
  split
  · exact read f.1 i (by omega)
  split
  · rename_i e
    rw [e,f.2.1]
  rw [show j+i=j+(a+2)+(i-(a+2)) by omega,read f.2.2 _ (by omega)]
  apply decide_eq_decide.mpr
  omega

theorem compare (f : Starts x j a b) (g : Starts y k a c) (t : b<c) :
    (∀i,i<a+b+3 → seen x (j+i)=seen y (k+i)) ∧
      seen x (j+(a+b+3))≠seen y (k+(a+b+3)) := by
  constructor
  · intro i l
    rw [f.level _ (by omega),g.level _ (by omega),decide_eq_true l,
      decide_eq_true (by omega : i<a+c+3)]
  rw [f.level _ (by omega),g.level _ (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),decide_eq_false (by omega : ¬a+b+3<a+b+3),
    decide_eq_true (by omega : a+b+3<a+c+3)]
  decide

def snapshot (x : Row) (k : Nat) := run x (69537*k)

theorem identical (d e : Bool) (u w : List Bool)
    (f : q (Down.control.raw d u) j=q (Down.control.raw e w) k)
    (g : seen (Down.control.raw d u) j=seen (Down.control.raw e w) k) :
    ∀i : Int,i≤220 → snapshot (Down.control.raw d u) j i=snapshot (Down.control.raw e w) k i := by
  intro i l
  by_cases a : i=220
  · subst i;exact g
  unfold q at f
  have v := Down.control.orbit d u j
  have m := Down.control.orbit e w k
  dsimp only at v m
  rw [snapshot,snapshot,v,m]
  simp only [Attach.board,f,if_pos (show i<220 by omega)]

def Stored (x y : Row) (j k n : Nat) :=
  let u := snapshot x j
  let w := snapshot y k
  (∀i : Int,i≤220 → u i=w i) ∧ ∃i : Int,221≤i ∧ i≤220+69537*↑n ∧
    u i≠w i ∧ EyeLatch.Trail u w i (69537*n) 220

theorem path (d e : Bool) (u w : List Bool) (f : Starts (Down.control.raw d u) j a b)
    (g : Starts (Down.control.raw e w) k a c) (r : q (Down.control.raw d u) j=q (Down.control.raw e w) k)
    (t : b<c) (i : Nat) (l : i<a+b+3) :
    Stored (Down.control.raw d u) (Down.control.raw e w) (j+i) (k+i) (a+b+3-i) := by
  obtain ⟨m,z⟩ := compare f g t
  have v : q (Down.control.raw d u) (j+i)=q (Down.control.raw e w) (k+i) := by
    cases i with
    | zero => exact r
    | succ i => rw [←Nat.add_assoc,←Nat.add_assoc,Down.next,Down.next,m _ (by omega)]
  have h := identical d e u w v (m _ l)
  rw [seen,seen,show j+(a+b+3)=j+i+(a+b+3-i) by omega,
    show k+(a+b+3)=k+i+(a+b+3-i) by omega,
    Nat.mul_add 69537 (j+i),Nat.mul_add 69537 (k+i),run_add,run_add] at z
  obtain ⟨s,a,p⟩ := EyeLatch.follows z
  have e : ¬s≤220 := fun b=>a (h s b)
  have := EyeLatch.bounds p
  exact ⟨h,s,by omega,by omega,a,p⟩

theorem Infinite.start (h : Live x) (v : Infinite x b) (n : Nat) :
    q x (date b n)=false ∧ Starts x (date b n) 0 (b+4*n) := by
  have g := v.prefix (date b n+width 0 (b+4*n))
  rw [split] at g
  obtain ⟨r,p⟩ := atDate h (Down.initial _) g.1
  have f := g.2
  rw [p,Nat.zero_add] at f
  rw [Nat.zero_add] at r
  have m := (block x (date b n) (word 0 (b+4*n)) []).1
  rw [List.append_nil,Transfer.size,terms] at m
  exact ⟨r,m.mp f⟩

theorem returns (d : Bool) (w : List Bool) (v : Infinite (Down.control.raw d w) b)
    (n m : Nat) (l : n<m) (i : Nat) (u : i<b+4*n+3) :
    let x := Down.control.raw d w
    Stored x x (date b n+i) (date b m+i) (b+4*n+3-i) := by
  have f := v.start (live d w) n
  have g := v.start (live d w) m
  have t := path d d w w f.2 g.2 (f.1.trans g.1.symm) (by omega) i (by omega)
  rw [Nat.zero_add] at t
  exact t

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer
