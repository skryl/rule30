import Rule30.HiddenTileBufferTerminal

namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks plain)
open Register (drive)

variable {x y : Row} {n t : Nat} {e : Bool}

theorem Finish.feed (p : Finish x n e) (s : 3≤n) (l : t≤spanTime n+9) :
    frame x t (boundary n)=lane false t (-1) ∧
    frame x t (boundary n+1)=(if t=spanTime n+9 then e else lane false t 0) := by
  obtain ⟨y,g,c,h⟩ := p
  obtain ⟨w,d,q⟩ := plain n
  have b : center n-↑(width (blanks n))=boundary n+1 := by
    unfold center boundary endTime spanTime;omega
  have v : ticks (blanks n)=spanTime n := d
  rw [Ruler.same h t _ (by omega),Ruler.same h t _ (by omega)]
  by_cases early : t<wait e
  · have u := g.hold c (by omega : t≤wait e)
    have f := u.endOf
    rw [b,q,Nat.add_zero] at f
    have z := Balance.lowBits ⟨t%17,by omega⟩ ⟨1,by decide⟩
    dsimp only [body,lane] at z
    rw [Nat.mod_mod,clock_mod,if_pos (by decide)] at z
    constructor
    · rw [show boundary n=boundary n+1-↑(span middle)+↑(77:Nat) by
        change _=boundary n+1-↑(78:Nat)+_;omega,f.1 _ (by decide)]
      exact z
    have a := (Curtain.trim u).bottom (g.1 _ early)
    rw [b,q,Nat.add_zero] at a
    rw [a,if_neg (by unfold wait at early;unfold spanTime;cases e <;> simp at early <;> omega)]
  have a := Register.feed (g.hot c) (I:=boundary n-1) (t:=t-wait e)
    (by omega) (by omega) (by omega) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : wait e≤t),
    show boundary n-1+1=boundary n by omega,
    show boundary n-1+2=boundary n+1 by omega,v] at a
  unfold lane HiddenTile.clock at a ⊢
  rw [show (t-wait e)%17=t%17 by unfold wait at *;omega] at a
  rw [a.1,a.2]
  refine ⟨rfl,?_⟩
  by_cases f : t=spanTime n+9
  · rw [if_pos f,show t%17=9 by unfold spanTime at f;omega]
    cases e
    · rw [if_pos (by unfold wait;simp;omega)]
    rw [if_neg (by unfold wait;simp;omega)]
    rfl
  rw [if_neg (by omega),if_neg f]

theorem Final.clock (p : Final x n e) (s : 3≤n) (l : t<spanTime n+9) :
    Strip (frame x t) (-(↑(endTime n):Int)) 2 (drive t) := by
  obtain ⟨a,b⟩ := p.track.feed s (t:=t) (by omega)
  rw [if_neg (by omega)] at b
  change Strip _ (boundary n) _ _
  intro i hi
  rcases show i=0 ∨ i=1 by omega with g|g
  · rw [g,Int.natCast_zero,Int.add_zero,a,drive]
    cases lane false t (-1) <;> cases lane false t 0 <;> rfl
  rw [g,Int.natCast_one,b,drive]
  cases lane false t (-1) <;> cases lane false t 0 <;> rfl

theorem Final.last (p : Final x n e) (s : 3≤n) :
    run x (spanTime n+9) (-1)=false ∧ run x (spanTime n+9) 0=e := by
  obtain ⟨a,b⟩ := p.track.feed s (Nat.le_refl _)
  rw [frame,show boundary n+↑(spanTime n+9)= -1 by unfold boundary endTime;omega,
    lane,HiddenTile.clock,show (spanTime n+9)%17=9 by unfold spanTime;omega] at a
  rw [frame,show boundary n+1+↑(spanTime n+9)=0 by unfold boundary endTime;omega,if_pos rfl] at b
  exact ⟨a,b⟩

end Rule30.HiddenTile.Buffer
