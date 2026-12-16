import Rule30.PentaTollSwiftBootFinite

/-! One emitting group before the two-pickup receiver. The incoming
bit is in the starting packet. With an open initial header, no western
cell or eastern tail cell needs to depend on that bit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Send
open Rule30.Two.Feedback
open Five (packet)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def cards : Program := fun j =>
  if j=0 then ⟨.triple,false,true⟩
  else if j<3 then ⟨.stop,false,false⟩
  else Remote.cards (j-3)

def menu (s : Option Bool) : Menu := fun g =>
  if g=0 then s else Remote.menu (g-1)

def row (s : Option Bool) (b : Bool) (w : List Bool) : Row := fun i =>
  if i<0 then supply cards (menu s) 0 i
  else if i<8 then (packet (face cards (menu s) 0 (false,b))).testBit i.toNat
  else if l : (i-8).toNat<w.length then w[(i-8).toNat] else false

theorem isolated (s : Option Bool) (w : List Bool) :
    EyeLatch.isolated (row s false w) (row s true w) := by
  intro i l
  rcases l with l|l
  · rw [row,row,if_pos l,if_pos l]
  rw [row,row,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem start (s : Option Bool) (b : Bool) (w : List Bool) :
    Ready (row s b w) cards (menu s) 0 (false,b) := by
  constructor
  · intro i u;rw [row,if_pos u]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

theorem handover (s : Option Bool) :
    supply cards (menu s) 3=supply Remote.cards Remote.menu 0 := by
  have a : ∀i,cards (3+i)=Remote.cards (0+i) := by
    intro i
    rw [cards,if_neg (by omega),if_neg (by omega),show 3+i-3=0+i by omega]
  have b : ∀i,menu s ((3+i)/3)=Remote.menu ((0+i)/3) := by
    intro i
    rw [menu,if_neg (by omega),show (3+i)/3-1=(0+i)/3 by omega]
  -- Supply equality also allows a change of program at the boundary.
  have t (i : Nat) : openGroup (menu s) (3+i)=openGroup Remote.menu (0+i) := by
    rw [openGroup,openGroup,b,fresh,fresh,show (3+i)%3=(0+i)%3 by omega]
  have d (i : Nat) : dest cards (menu s) (3+i)=dest Remote.cards Remote.menu (0+i) := by
    funext q
    simp only [dest,take,face,Nat.add_assoc,a,t,b]
  have f (i : Nat) (x : Row) :
      load cards (menu s) (3+i) x=load Remote.cards Remote.menu (0+i) x := by
    simp only [load,mid,last,d,lead,take,Nat.add_assoc,a,t]
  have h (i k : Nat) : build cards (menu s) (3+i) k=build Remote.cards Remote.menu (0+i) k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [build,build,f,Nat.add_assoc,Nat.add_assoc,ih]
  funext j
  rw [supply,supply]
  exact congrArg (fun u : Row => if j<0 then u j else false) (h 0 ((-j).toNat/139074+1))

variable {s : Option Bool} {b : Bool} {x : Row}

theorem move {j : Nat} {a c : Bool} (e : Ready x cards (menu s) j (false,a))
    (u : update x cards (menu s) j (false,a)=(false,c)) :
    Ready (run x length) cards (menu s) (j+1) (false,c) := by
  have r := (effect (p:=cards) (s:=menu s) (j:=j) (a:=(false,a)) e.installed).restored
  rwa [u] at r

theorem data {j : Nat} (e : Ready x cards (menu s) j (false,b)) : x 4=b :=
  (e.data 4 (by decide)).symm.trans (reads _ _ _)

theorem sends (e : Ready x cards (menu s) 0 (false,b)) :
    lights x=[b,b,b] ∧ x 4=b ∧ run x 139074 4=s.getD b ∧ run x 278148 4=s.getD b ∧
    Fits (run x 417222) Remote.cards Remote.menu := by
  have t := (effect (p:=cards) (s:=menu s) (j:=0) (a:=(false,b)) e.installed).output
  have r : (cards 0).act.bits ((cards 0).admit (false,b))=[b,b,b] := by cases b <;> rfl
  have e1 := move (c:=s.getD b) e (by cases s <;> cases b <;> rfl)
  have e2 := move (c:=s.getD b) e1 (by cases s <;> cases b <;> rfl)
  have e3 := move (c:=false) e2 (by cases s <;> cases b <;> rfl)
  rw [←run_add] at e2
  rw [←run_add,←run_add,Ready,handover] at e3
  exact ⟨t.trans r,data e,data e1,data e2,e3⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Send
