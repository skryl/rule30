import Rule30.PentaNeedleWall

/-! Shift only the observer's coordinates. From tick 162 onward all
five needed ranks coincide with the corresponding unbounded Train
on every strobe, including all the computed visits and masks. -/
namespace Rule30.Penta.Needle.One
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def scene (b : Bool) := view train (row b) 162 201566

theorem after (b : Bool) (j : Int) (l : -8≤j) :
    Ruler.frame (source b) 162 j=train.phase (phase b) j := by
  let i := (j+8).toNat
  have h := ((origin b).run 162 i).trans ((later b i).symm)
  rw [show (-8:Int)+↑i=j by unfold i;omega] at h
  exact h

theorem location (b : Bool) (u : Nat) (i : Fin 5) :
    scene b u i.val=table train (phase b) u i.val := by
  have g : -8≤train.ray i.val := by
    have f : dist i.val≤8 := (show ∀j : Fin 5,dist j.val≤8 by decide) i
    rw [taps i]
    omega
  have v := Ruler.same (after b) (train.period*u) _ g
  rw [←Ruler.add] at v
  rw [scene,view,region _ _ _ (by omega),←see,view,Nat.zero_add,Int.add_zero]
  exact v

theorem present (b : Bool) (i : Fin 5) : scene b 0 i.val=bit b i.val :=
  (location b 0 i).trans (bits b i)

theorem loaded (b : Bool) : Loaded (scene b) (input b) := by
  intro i h
  change i<2 at h
  rcases i with _|_|i
  · exact present b 0
  · exact present b 1
  omega

theorem clock (b : Bool) : Counts (scene b) 5 := by
  intro i h t l
  let j := (⟨i,h⟩ : Fin 5)
  rw [location b _ j,location b _ j,location b _ j]
  exact counts train (phase b) 5 i h t l

theorem date (b : Bool) (i : Fin 5) :
    walk program (scene b) 2 i.val=calendar b i.val := by
  have e := active b i
  have f := dates (loaded b) (p:=program) (k:=i.val) (smaller (clock b) e.2)
    (Veil.earlier_live _ _ _ e.1)
  refine f.trans (Eq.trans ?_ (listed b i))
  change book (scene b 0) i.val (tape b i.val)=_
  rw [book,book,pack_eq i.val _ (M:=scene b 0) (N:=bit b) (fun j _ v =>
    present b ⟨j,Nat.lt_of_lt_of_le v e.2⟩)]

theorem heads (b : Bool) (i : Fin 5) :
    head (scene b) i.val (walk program (scene b) 2 i.val)=(tape b i.val).head?.getD false :=
  physical (loaded b) (smaller (clock b) (active b i).2) (active b i).1

theorem produced (b : Bool) (i : Fin 5) :
    write program (scene b) i.val (walk program (scene b) 2 i.val)=
      Veil.issue program i.val ((tape b i.val).head?.getD false) := by
  rw [write,heads]

theorem contact (b : Bool) : run (row b) 2338 203896=b := by
  have g : head (scene b) 4 (walk program (scene b) 2 4)=(tape b 4).head?.getD false :=
    heads b 4
  have d : walk program (scene b) 2 4=⟨5,272⟩ := date b 4
  have a : train.ray 4= -8 := taps 4
  rw [d,(generations b).2.1,head,scene,view,a] at g
  change run (row b) (162+8*272) (-8+↑(162+8*272:Nat)+201566)=b at g
  rw [show 162+8*272=2338 by decide,
    show (-8:Int)+↑(2338:Nat)+201566=203896 by decide] at g
  exact g

end Rule30.Penta.Needle.One
