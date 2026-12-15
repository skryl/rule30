import Rule30.HiddenTilePineRepeat

/-! A finite suffix of the infinite installation suffices to
replay any given number of jobs. The result applies to ordinary
or edited histories throughout their complete causal cones. -/
namespace Rule30.HiddenTile.Pine.Stream
open Alder (change)

def Prepares (x : Row) (f : Feed) (s : Bool) (k : Nat) :=
  (∀i : Int, -16971*↑k≤i → i<0 → x i=build f 0 k i) ∧
  x 0=s ∧ ∀i,0<i → x i=false

variable {x y : Row} {f : Feed} {s : Bool} {k a d t : Nat} {i : Int}

theorem cover {l : 0<d} {w : List Bool}
    (g : Aligned ((install f a d l).row w) f 0 s) (k : Nat) :
    Prepares ((install f a d l).row w) f s k := by
  refine ⟨?_,g.1,?_⟩
  · intro i lo hi
    rw [g.2 _ hi,supply,if_pos hi]
    exact stable _ _ _ _ _ hi (by omega) (by omega)
  intro i hi
  rw [Encoding.row]
  simp only [install,List.length_ofFn]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

theorem Prepares.identical (p : Prepares x f s k) (q : Prepares y f s k)
    (h : -16971*↑k≤i) : x i=y i := by
  rcases Int.lt_trichotomy i 0 with lo|e|hi
  · rw [p.1 _ h lo,q.1 _ h lo]
  · rw [e,p.2.1,q.2.1]
  rw [p.2.2 _ hi,q.2.2 _ hi]

theorem Prepares.ordinary (p : Prepares x f s k) (q : Prepares y f s k)
    (h : -16971*↑k≤i-↑t) : run x t i=run y t i :=
  light_cone (fun _ _ _ => p.identical q (by omega))

theorem Prepares.veto (p : Prepares x f s k) (q : Prepares y f s k)
    (h : -16971*↑k≤i-↑t) (u : Nat) (j : Int) :
    change x u j t i=change y u j t i := by
  rw [change,change]
  split
  · exact p.ordinary q h
  apply light_cone
  intro m g _
  rw [Mast.flip,Mast.flip,p.ordinary q (by omega : -16971*↑k≤m-↑u)]

def toggle : Feed := fun _ => (true,true)

theorem phase (s : Bool) (n k : Nat) :
    evolve toggle n s k=(s ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    rw [evolve,ih,update,toggle]
    by_cases h : k%2=1
    · rw [decide_eq_true h,decide_eq_false (by omega)]
      cases s <;> rfl
    rw [decide_eq_false h,decide_eq_true (by omega)]
    cases s <;> rfl

theorem alternating :
    ∃a d,∃l : 0<d,a+d≤bound 1 ∧
      ∀w,Aligned ((install toggle a d l).row w) toggle 0 (w.head?.getD false) :=
  recurring (n:=0) (p:=1) (f:=toggle) ⟨by decide,fun _ _ => rfl⟩

theorem toggled (g : Aligned x toggle 0 s) (k m : Nat) :
    let i : Int := -7156*↑(k+1+m)
    run x (elapsed (k+1+m)) i=(s ^^ decide ((k+1+m)%2=1)) ∧
    editedRun x 0 k 6 72 (elapsed (k+1+m)) i=decide (m%2=1) ∧
    editedRun x 0 k 790 849 (elapsed (k+1+m)) i=decide (m%2=1) := by
  obtain ⟨_,_,a,b⟩ := g.occupied (k:=k) rfl
  refine ⟨(g.signal _).trans (phase ..),?_,?_⟩
  · have p := (a.continueAt (by decide) m).1
    rwa [Fir.view,Int.add_zero,phase,Bool.false_xor] at p
  have p := (b.continueAt (by decide) m).1
  rwa [Fir.view,Int.add_zero,phase,Bool.false_xor] at p

end Rule30.HiddenTile.Pine.Stream
