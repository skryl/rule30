import Rule30.HiddenTileCedarReset

/-! A finite suffix of the infinite installation suffices to
replay any given number of jobs. The result applies to ordinary
or edited histories throughout their complete causal cones. -/
namespace Rule30.HiddenTile.Cedar
open Alder (change)

def Prepares (x : Row) (f : Feed) (s : Bool) (k : Nat) :=
  (∀i : Int, -21646*↑k≤i → i<0 → x i=build f 0 k i) ∧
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
    (h : -21646*↑k≤i) : x i=y i := by
  rcases Int.lt_trichotomy i 0 with lo|e|hi
  · rw [p.1 _ h lo,q.1 _ h lo]
  · rw [e,p.2.1,q.2.1]
  rw [p.2.2 _ hi,q.2.2 _ hi]

theorem Prepares.ordinary (p : Prepares x f s k) (q : Prepares y f s k)
    (h : -21646*↑k≤i-↑t) : run x t i=run y t i :=
  light_cone (fun _ _ _ => p.identical q (by omega))

theorem Prepares.veto (p : Prepares x f s k) (q : Prepares y f s k)
    (h : -21646*↑k≤i-↑t) (u : Nat) (j : Int) :
    change x u j t i=change y u j t i := by
  rw [change,change]
  split
  · exact p.ordinary q h
  apply light_cone
  intro m g _
  rw [Mast.flip,Mast.flip,p.ordinary q (by omega : -21646*↑k≤m-↑u)]

theorem literal {l : 0<d}
    (g : ∀w,Aligned ((install f a d l).row w) f 0 (w.head?.getD false)) :
    Mast.flip ((install f a d l).row [false]) 0=(install f a d l).row [true] := by
  funext i
  rw [Mast.flip]
  rcases Int.lt_trichotomy i 0 with lo|e|hi
  · rw [if_neg (by omega),(g [false]).2 _ lo,(g [true]).2 _ lo]
  · rw [if_pos e,e,(g [false]).1,(g [true]).1];rfl
  rw [if_neg (by omega),(cover (g [false]) 0).2.2 _ hi,(cover (g [true]) 0).2.2 _ hi]

theorem forever :
    ∃a d,∃l : 0<d,a+d≤bound 1 ∧
      ∀w,Aligned ((install hold a d l).row w) hold 0 (w.head?.getD false) :=
  recurring (n:=0) (p:=1) (f:=hold) ⟨by decide,fun _ _ => rfl⟩

theorem alternating :
    ∃a d,∃l : 0<d,a+d≤bound 1 ∧
      ∀w,Aligned ((install toggle a d l).row w) toggle 0 (w.head?.getD false) :=
  recurring (n:=0) (p:=1) (f:=toggle) ⟨by decide,fun _ _ => rfl⟩

theorem cycle :
    ∃e : Encoding,Mast.flip (e.row [false]) 0=e.row [true] ∧
      (∀s k,Spruce.Window (tape (e.row [s]) k) s) ∧
      (∀k m,occupied (tape (e.row [true]) (k+1+m)) ∧
        ¬occupied (editedTape (e.row [true]) k 0 738 (k+1+m)) ∧
        ¬occupied (editedTape (e.row [true]) k 98 831 (k+1+m))) := by
  obtain ⟨a,d,l,_,g⟩ := forever
  exact ⟨install hold a d l,literal g,fun s k => (g [s]).holds k,changes (g [true])⟩

theorem alternatingCycle :
    ∃e : Encoding,Mast.flip (e.row [false]) 0=e.row [true] ∧
      ∀s k,Spruce.Window (tape (e.row [s]) k) (s ^^ decide ((k+1)%2=1)) := by
  obtain ⟨a,d,l,_,g⟩ := alternating
  refine ⟨install toggle a d l,literal g,fun s k => ?_⟩
  have q := (g [s]).tape k
  rw [phase] at q
  exact q

end Rule30.HiddenTile.Cedar
