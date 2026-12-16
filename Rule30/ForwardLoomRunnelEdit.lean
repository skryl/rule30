import Rule30.ForwardLoomRunnelSplice

/-! The pre-edit value of the penultimate child is a real
transition 1 to 0 at site 7. Raising the final zero alone makes
that transition disappear. All later detector contacts vanish. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly.Home.Nine (found detector sensor beat)
open Bobbin (high)
open Plait (period6)

def firstFour (r : Nat) := piece r true++piece r true++piece r true++piece r false
def previous (r : Nat) := period6*(3*width r+1)
def patch (x : Row) (r : Nat) := high (run x (editTime r))
def changed (x : Row) (r t : Nat) :=
  if t<editTime r then run x t else run (patch x r) (t-editTime r)
def foundEdit (x : Row) (r t : Nat) :=
  ∀u,u<4096 → changed x r (t+u) sensor=beat 0 u

variable {x : Row} {w : Script} {d i r n : Nat}

theorem before (r : Nat) : time (symbols (firstFour r))=previous r := by
  rw [time,symbols,List.length_map,previous,firstFour,low,width]
  congr 1
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem early (g : Ready x (tip r++w) 3) : run x (previous r) 7=true := by
  rw [tip,show initialPart r=firstFour r++piece r true by rfl,symbolsAppend,List.append_assoc] at g
  have h := g.after
  rw [before] at h
  simp only [firstFour,symbolsAppend,append,letter] at h
  exact h.sample 7 (by decide)

theorem raise (g : Ready x w 3) :
    x 7=false ∧ Ready (high x) w 0 ∧ ∀j,j≠7 → high x j=x j := by
  refine ⟨g.sample 7 (by decide),?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀q : Fin 8,(HiddenTile.Holly.data 0).testBit q.val=
      (if (0:Int)+↑q.val=7 then true else (HiddenTile.Holly.data 3).testBit q.val) := by decide
  rw [Bobbin.high,e ⟨j,h⟩,g.word j (by change j<10;omega)]

theorem Ready.zero (g : Ready x (tip r++w) 3) :
    Ready (run x (editTime r)) w 3 := by
  have u := g.after
  rwa [spent,tip,Runnel.zero] at u

theorem Loaded.lost (g : Loaded x d i i n) (h : r<d) (l : 0<n) :
    run x (previous r) 7=true ∧ run x (editTime r) 7=false ∧
    changed x r (previous r) 7=true ∧ changed x r (editTime r) 7=true ∧
    ∀j,j≠7 → changed x r (editTime r) j=run x (editTime r) j := by
  obtain ⟨w,e,_,_⟩ := cut i h l
  rw [Loaded,e] at g
  have b : previous r<editTime r := by unfold previous editTime period6;have := nonempty r;omega
  rw [changed,if_pos b,changed,if_neg (by omega),Nat.sub_self]
  exact ⟨early g,(raise g.zero).1,early g,rfl,(raise g.zero).2.2⟩

theorem Loaded.columnEdit (g : Loaded x d i i n) (h : r<d) (l : 0<n) (t : Nat) :
    changed x r t sensor=run (row (track d i i n) 6) t sensor := by
  obtain ⟨w,e,p,q⟩ := cut i h l
  have u := loaded (track d i i n) 6
  rw [Loaded,e] at g
  rw [changed]
  split
  · rename_i z
    rw [←e] at g
    apply g.same u
    rw [e,timeAdd,spent]
    omega
  rename_i z
  rw [e] at u ⊢
  have v := u.after
  rw [spent,tip,veto] at v
  have a := (raise g.zero).2.1.coalesce v (p.trans q.symm) (t-editTime r)
  rwa [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt z)] at a

theorem Loaded.veto (g : Loaded x d i i n) (h : r<d) (l : 0<n) (t : Nat) :
    ¬foundEdit x r t ∧ ¬detector.fires (changed x r t) := by
  have u := loaded (track d i i n) 6
  constructor
  · intro a
    apply (u.none (rejected _ _ _ _) t).1
    intro j b
    rw [←g.columnEdit h l]
    exact a j b
  obtain ⟨w,e,p,_⟩ := cut i h l
  rw [Loaded,e] at g
  rw [changed]
  split
  · rename_i a
    exact (g.early (by rw [timeAdd,spent];omega)).2
  exact ((raise g.zero).2.1.none p _).2

end Rule30.ForwardLoom.Runnel
