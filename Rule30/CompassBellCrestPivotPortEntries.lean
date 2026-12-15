import Rule30.CompassBellCrestPivotPortCode

/-!
Changing either entry in an arbitrary instruction amounts to changing
just that site in the entire row at the moment of the physical test.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port
open Ruler (frame)

variable {x y : Row} {a b v w s : Bool} {n t : Nat} {j : Int}
  {cs ds : List Card} {c : Card}

theorem forward (h : ∀i≥j,x i=y i) (t : Nat) :
    ∀i≥j+↑t,run x t i=run y t i := by
  intro i hi
  have g := Ruler.same h t (i-↑t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at g

theorem preserved (as : List Card)
    (p : State x a b n s (as++cs)) (q : State y v w n s (as++ds)) (len : cs.length=ds.length)
    (h : ∀i≥origin n (as++cs).length,x i=y i) :
    ∀i≥origin n cs.length,run x (duration as.length) i=run y (duration as.length) i := by
  induction as generalizing x y s with
  | nil => exact h
  | cons c as ih =>
    rw [List.cons_append] at p q h
    rw [show duration (c::as).length=7+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add,run_add]
    apply ih p.next q.next
    let j := origin n (c::(as++cs)).length
    have g : ∀i≥j-14,x i=y i := by
      intro i hi
      by_cases e : j≤i
      · exact h i e
      have f := p.2 i (by change i<j;omega)
      have l : origin n (c::(as++ds)).length=j := by
        unfold j;rw [List.length_cons,List.length_cons,List.length_append,List.length_append,len]
      have r := q.2 i (by rw [l];omega)
      rw [f,r,chain,chain,l,paint,paint,if_neg (by change ¬i<j-14;omega),if_neg (by omega)]
    intro i hi
    apply forward g
    unfold j origin
    rw [List.length_cons]
    unfold origin at hi;omega

theorem relative (a b v w s : Bool) (as : List Card) (len : cs.length=ds.length) :
    ∀i≥origin (margin (as++cs).length) cs.length,
      run (load a b s (as++cs)) (duration as.length) i=
      run (load v w s (as++ds)) (duration as.length) i := by
  have l : (as++cs).length=(as++ds).length := by rw [List.length_append,List.length_append,len]
  have p := initial a b s (as++cs)
  have q := initial v w s (as++ds)
  rw [←l] at q
  apply preserved as p q len
  intro i hi
  change first (as++cs).length≤i at hi
  by_cases e : first (as++cs).length=i
  · have z := q.1
    rw [←l] at z
    rw [←e,first,p.1,z]
  replace e : first (as++cs).length<i := by omega
  rw [above _ _ _ _ _ e,above _ _ _ _ _ (by rwa [←l]),l]

def site (m k : Nat) := origin (margin (m+1+k)) (k+1)

theorem entries (a b s : Bool) (as : List Card) (c : Card) (cs : List Card) (l r : Bool) :
    run (load a b s (as++c.flip l r::cs)) (duration as.length)=
      edit (run (load a b s (as++c::cs)) (duration as.length))
        (site as.length cs.length) l r false := by
  have p := (across as (initial a b s (as++c::cs))).edit l r false
  have q := across as (initial a b s (as++c.flip l r::cs))
  rw [Bool.xor_false] at p
  have g := relative (cs:=c.flip l r::cs) (ds:=c::cs) a b a b s as rfl
  have l1 : (as++c.flip l r::cs).length=(as++c::cs).length := by simp
  rw [l1] at q g
  have z : site as.length cs.length=origin (margin (as++c::cs).length) (c::cs).length := by
    rw [site,List.length_append,List.length_cons]
    congr 2;omega
  rw [z]
  funext i
  by_cases h : i<origin (margin (as++c::cs).length) (c::cs).length
  · exact (q.2 i h).trans (p.2 i h).symm
  have e : origin (margin (as++c::cs).length) (c::cs).length≤i := by omega
  rw [g _ e,edit,if_neg (by omega),if_neg (by omega)]
  simp

end Rule30.HiddenTile.Difference.Pivot.Port
