import Rule30.DoubleRelayBobbinTrackLatchEdgeScript

/-! The leading zeros of every marked frame give a run of consecutive
Walker highs. In either installation their phases progress by a unit
modulo seven. Each consecutive seven therefore covers every phase. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable {p v x : Word} {H : Prop} {i n k j : Nat}

private theorem zeros (u : Word) (bound : k<8*n) :
    (Weave.input (Z n++u))[k]?=some (decide (k%8=0)) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have h : Z (n+1)++u=false::(Z n++u) := by rw [Z,List.replicate_succ];rfl
    rw [h,Weave.input,List.flatMap_cons,←Weave.input]
    by_cases e : k<8
    · rw [List.getElem?_append_left (show k<(Weave.letter false).length from e)]
      exact (show ∀m : Fin 8,(Weave.letter false)[m.val]?=some (decide (m.val%8=0))
        from by decide) ⟨k,e⟩
    rw [List.getElem?_append_right (show (Weave.letter false).length≤k from Nat.le_of_not_gt e),
      show (Weave.letter false).length=8 from rfl,ih (by omega),show (k-8)%8=k%8 by omega]

def Boundary (p v : Word) (i n : Nat) :=
  ∃u,iterateSource CTS.next (initial p v) i=initial p (Z n++u)

theorem phase (h : Emitter p v H) (b : Boundary p v i n) : i%8=0 := by
  obtain ⟨_,e⟩ := b
  rw [←Clock.phase h i,e]
  rfl

theorem prefix_bit (b : Boundary p v i n) (l : k<8*n) :
    High (initial p v) (i+k) ↔ k%8=0 := by
  obtain ⟨u,e⟩ := b
  have q : k<(initial p (Z n++u)).tape.length := by
    change k<(Weave.input (Z n++u)).length
    rw [Weave.length,List.length_append,Z_length];omega
  rw [High,Code.plus,e,(Timing.cut _ _ q).2,show (initial p (Z n++u)).tape=Weave.input (Z n++u)
    from rfl,zeros u l]
  simp

theorem edge (b : Boundary p v i n) (k : Nat) (l : k+1<n) :
    Bell.Adj (initial p v) (i+8*k) (i+8*(k+1)) := by
  refine ⟨(prefix_bit b (by omega)).mpr (by omega),(prefix_bit b (by omega)).mpr (by omega),
    by omega,?_⟩
  intro t a w z
  rw [show t=i+(t-i) by omega,prefix_bit b (by omega)] at z
  omega

theorem six (h : Emitter p v H) (b : Boundary p v i n) (r : 0<n) :
    Queue.body (Duo.expanded p v (Duo.pos p v i))%7=6 := by
  have f := phase h b
  have a : High (initial p v) i := (prefix_bit b (k:=0) (by omega)).mpr rfl
  obtain ⟨u,e⟩ := b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt r)
  let w := Z m++u
  have z : Duo.original p v i=Weave.input (false::w) := by
    change (iterateSource CTS.next (initial p v) i).tape=_
    rw [e,Z,List.replicate_succ]
    rfl
  have j : Duo.expanded p v (Duo.rank p v i)=Z 16 ++ (Weave.letter false++Duo.tape w) := by
    rw [Duo.retained h,z,Duo.shift _ (i:=i) (j:=0) (by omega),
      ←Duo.tape,Duo.encode,List.flatMap_cons,←Duo.encode,List.append_assoc]
  rw [Duo.pos,(Duo.source _ _ _).mpr a,Duo.pre,if_pos ⟨rfl,by omega⟩]
  have t := Span.blanks (p:=Duo.program p) (w:=Duo.tape v) (n:=16) (t:=Duo.rank p v i) j
  rw [Duo.expanded,t,Queue.append,Nat.add_mod,Nat.mul_mod,Duo.tape_mass,Nat.mul_zero,Nat.add_zero,
    Nat.mod_mod]
  decide +kernel

def stride (lit : Bool) := if lit then 5 else 6

theorem progression (t : Duo.Tuned p) (h : Emitter p v H) (b : Boundary p v i n)
    (lit : Bool) (d k : Nat) (l : k<n) :
    Duo.mark p v lit d (i+8*k)%7=(d+Duo.left lit+stride lit*k)%7 ∧
    Duo.pos p v (i+8*k)=Duo.rank p v i+16+24*k := by
  have f := phase h b
  induction k with
  | zero =>
    have a : High (initial p v) i := (prefix_bit b (k:=0) (by omega)).mpr rfl
    have r := six h b l
    rw [Nat.mul_zero,Nat.add_zero,Duo.mark,Duo.date t h]
    constructor
    · cases lit <;> simp only [Duo.factor,Duo.left,Bool.false_eq_true,if_true,if_false] <;> omega
    rw [Duo.pos,(Duo.source _ _ _).mpr a,Duo.pre,if_pos ⟨rfl,by omega⟩]
  | succ k ih =>
    obtain ⟨z,q⟩ := ih (by omega)
    have a := edge b k l
    have y := Duo.jump t h a
    have u := Duo.next_gap a
    rw [show (i+8*k)%8=0 by omega,show i+8*(k+1)-(i+8*k)=8 by omega,
      show Duo.tone 0 8=5 by decide] at y
    rw [Duo.post,if_neg (by omega),Duo.pre,if_pos ⟨rfl,by omega⟩] at u
    rw [Duo.mark,Duo.date t h] at z ⊢
    cases lit <;> simp only [Duo.factor,stride,Bool.false_eq_true,if_true,if_false] at * <;> omega

def Run (f : Nat → Prop) (lit : Bool) (d n : Nat) (r : Nat → Nat) :=
  (∀k,k<n → f (r k) ∧ r k%7=(d+Duo.left lit+stride lit*k)%7) ∧
    ∀k,k+1<n → TrackChime.adjacent f (r k) (r (k+1))

theorem block (t : Duo.Tuned p) (h : Emitter p v H) (b : Boundary p v i n)
    (lit : Bool) (d : Nat) :
    Run (Duo.pulses p v lit d) lit d n
      (fun k => Duo.arrival p v lit d (Duo.rank p v i+16+24*k)) := by
  constructor
  · intro k l
    obtain ⟨g,e⟩ := progression t h b lit d k l
    dsimp only
    rw [←e]
    exact ⟨(Duo.presented h lit d _).mpr
      ⟨_,(prefix_bit b (k:=8*k) (by omega)).mpr (by omega),rfl⟩,g⟩
  intro k l
  dsimp only
  rw [←(progression t h b lit d k (by omega)).2,←(progression t h b lit d (k+1) l).2]
  exact (Duo.heard h lit d _ _).mpr (edge b k l)

private theorem cycle (a r : Nat) (v : r<7) (lit : Bool) :
    ∃k,k<7 ∧ (a+stride lit*k)%7=r := by
  cases lit
  · refine ⟨(a+7-r)%7,by omega,?_⟩
    change (a+6*((a+7-r)%7))%7=r
    omega
  refine ⟨(3*r+21-3*(a%7))%7,by omega,?_⟩
  change (a+5*((3*r+21-3*(a%7))%7))%7=r
  omega

theorem Run.cover {f : Nat → Prop} {lit : Bool} {d : Nat} {r : Nat → Nat}
    (e : Run f lit d n r) (j : Nat) (a : Fin 7) (l : j+7≤n) :
    ∃k,j≤k ∧ k<j+7 ∧ f (r k) ∧ r k%7=a.val := by
  obtain ⟨k,y,u⟩ := cycle (d+Duo.left lit+stride lit*j) a.val a.isLt lit
  obtain ⟨b,h⟩ := e.1 (j+k) (by omega)
  rw [Nat.mul_add,←Nat.add_assoc] at h
  exact ⟨_,by omega,by omega,b,h.trans u⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window
