import Rule30.TrackSpoolSpindleAxleBankAlarm

/-!
Each operand has a disjoint physical field of 326 sites. Replacing
the operand changes no other part of the initial row, including the
clock and its cap. The repeated visits survive on this same row.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open Weighted (Op cells)
set_option maxHeartbeats 900000
set_option maxRecDepth 5100

def offset (T m n : Nat) := target T m+Station.point (endAt T m) n
def layout (x : Row) (T : Nat) (w : List Entry) (n : Nat) :=
  view (receiver x T w n) (-offset T w.length n)
def slot (T m i : Nat) := line (register T m) i-998

variable {x : Row} {T n i L : Nat} {j : Int} {b : Bool}
  {p w : List Entry} {e : Entry}

theorem openSide (l : target T w.length≤j) :
    layout x T w n j=plant x T w j := by
  have z := (ordered T w.length).2.1
  rw [layout,view,receiver,Station.instrument,Station.close,
    if_neg (by unfold offset Station.point;omega),Station.seat,view,view,offset]
  congr 1
  omega

theorem prior (u : List Op) (v : List Op) (a : Nat) (l : a<cells u) :
    Weighted.back (u++v) a=Weighted.back u a := by
  induction u generalizing a with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons c u ih =>
    rw [cells] at l
    rw [List.cons_append,Weighted.back,Weighted.back]
    split
    · rfl
    exact ih _ (by omega)

theorem later (u : List Op) (v : List Op) (a : Nat) (l : cells u≤a) :
    Weighted.back (u++v) a=Weighted.back v (a-cells u) := by
  induction u generalizing a with
  | nil => simp [cells]
  | cons c u ih =>
    rw [cells] at l
    rw [List.cons_append,Weighted.back,if_neg (by omega),ih _ (by omega),
      cells,Nat.sub_sub]

theorem localData (x : Row) (T : Nat) (p w : List Entry) (f : Opcode) (b c : Bool)
    (j : Int) (l : j<slot T (p.length+(w.length+1)) p.length ∨
      slot T (p.length+(w.length+1)) p.length+326≤j) :
    plant x T (p++(f,b)::w) j=plant x T (p++(f,c)::w) j := by
  let m := p.length+(w.length+1)
  let h := lead++code p++before f
  let k := after f++code w++exit
  have sc (d : Bool) : script (p++(f,d)::w)=h++(data d::k) := by
    simp only [script,code,List.flatMap_append,List.flatMap_cons,command,h,k,
      List.append_assoc,List.cons_append]
  have g : cells h=652+width p.length+672 := by
    rw [show h=lead++code p++before f by rfl,(Square.append _ _ 0).2.2,
      (Square.append _ _ 0).2.2,cost,(table f b).1]
    rfl
  rw [plant,plant,List.length_append,List.length_append,List.length_cons,List.length_cons]
  split
  next a =>
    rw [Weighted.initial,Weighted.initial,if_pos a,if_pos a,sc b,sc c]
    unfold slot line register start at l
    by_cases z : (port T m-j-1).toNat<cells h
    · rw [prior _ _ _ z,prior _ _ _ z]
    have r : cells h≤(port T m-j-1).toNat := by omega
    rw [later _ _ _ r,later _ _ _ r,Weighted.back,Weighted.back,
      (table f b).2.2.1,(table f c).2.2.1]
    unfold m at *
    rw [if_neg (by omega),if_neg (by omega)]
  rfl

theorem isolated (x : Row) (T n : Nat) (p w : List Entry) (f : Opcode) (b c : Bool)
    (j : Int) :
    let m := p.length+(w.length+1)
    let s := slot T m p.length-offset T m n
    j<s ∨ s+326≤j →
      receiver x T (p++(f,b)::w) n j=receiver x T (p++(f,c)::w) n j := by
  dsimp only
  intro a
  simp only [receiver,Station.instrument,Station.close,List.length_append,List.length_cons]
  split
  · rfl
  rw [Station.seat,Station.seat,view,view,view,view]
  apply localData
  unfold offset at a
  omega

theorem shown (x : Row) (T n : Nat) (p : List Entry) (e : Entry) (w : List Entry) :
    let m := (p++e::w).length
    receiver x T (p++e::w) n (slot T m p.length-offset T m n+116)=e.2 := by
  let m := (p++e::w).length
  let j := line (register T m) p.length
  have a : target T m≤read j := by
    unfold read j target stop line width m
    rw [List.length_append,List.length_cons]
    omega
  change receiver x T _ n (slot T m p.length-offset T m n+116)=_
  rw [show slot T m p.length-offset T m n+116= -offset T m n+read j by
    unfold slot read j;omega]
  have s := openSide (x:=x) (w:=p++e::w) (n:=n) a
  exact s.trans (literalData (p:=p) (e:=e) (w:=w) (literal _ _ _))

theorem Boot.repeated (h : Boot x T L b) (n : Nat) (p : List Entry) (e : Entry)
    (w : List Entry) (m : Nat) :
    let u := p++e::w
    let y := layout x T u n
    let j := line (register T u.length) p.length
    y (read j)=e.2 ∧ Visit (frame y (readTime T L u.length p.length m)) j (eval p b) e w := by
  let u := p++e::w
  let k := beginAt T u.length
  have a := h.loaded u
  have z := h.blank u k (Nat.le_of_lt (ordered T _).1)
  have g := State.prefixRun (p:=p) (r:=e::w) a
  have v := recurs (T:=T) z u.length (time p.length) m
  have j : lower (line (register T u.length) p.length) (e::w)=target T u.length := by
    unfold target lower stop line width u
    rw [List.length_append]
    omega
  refine ⟨?_,transfer g ?_⟩
  · have r := (h.loop p e w m).1
    rw [openSide (by rw [←j];unfold u lower stop line read width;rw [List.length_cons];omega)]
    exact r
  intro i l
  rw [j] at l
  rw [Ruler.same (a:=target T u.length) (y:=plant x T u) (fun _ l=>openSide l) _ _ l]
  change frame _ (k+time p.length+clock T L u.length*m) i=frame (frame _ k) _ i
  rw [Nat.add_assoc,Ruler.add]
  exact v _ l

end Rule30.TrackSpool.Spindle.Axle.Bank
