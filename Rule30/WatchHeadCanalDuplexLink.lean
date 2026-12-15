import Rule30.WatchHeadCanalDuplexCell

/-! Steering uses only the desired future western half-line.
The current two controls are added afterwards. Their influence
on the later board is confined to the register and its east. -/
namespace Rule30.Cable.Duplex
open Center.Reverse (word short)
open Center (word_bit)
open Dual.Guard (same)
open Quick.Seven.Library.Steer.Back (repair restore)
open Ferry (Below)
open Ruler (frame)
set_option maxRecDepth 4500

def join (m : Int) (x y : Row) : Row := fun i => if i<m then x i else y i
def top (m : Int) (p : Pair) : Row := fun i => (plate p).testBit (i-(m-18)).toNat
def anchor (m : Int) (y : Row) :=
  repair (top m hold) 9 (m-10) (join (m-9) y (run (top m hold) 9))
def link (m : Int) (p : Pair) (y : Row) := join (m-18) (anchor m y) (top m p)
def east (m : Int) (p : Pair) (x : Row) := run (join m (top m p) x) 9

variable {m : Int} {p : Pair} {x y : Row}

theorem Ready.below (h : Ready x m p) (g : Below y x m) : Ready y m p :=
  (same (fun i _ s => g i (by omega))).trans h

theorem Cap.below (h : Cap x m) (g : Below y x m) : Cap y m :=
  (same (fun i _ s => g i (by omega))).trans h

theorem topReady (m : Int) (p : Pair) : Ready (top m p) m p := by
  unfold Ready
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<18
  · rw [word_bit _ _ h,top,show m-18+↑j-(m-18)=↑j by omega,show (↑j:Int).toNat=j by omega]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h)
  have k : plate p<2^18 := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k l)]

theorem ready (m : Int) (p : Pair) (y : Row) : Ready (link m p y) m p := by
  unfold Ready
  rw [same (y:=top m p) (fun i l _ => by rw [link,join,if_neg (by omega)])]
  exact topReady m p

theorem reaches (m : Int) (y : Row) :
    run (anchor m y) 9=join (m-9) y (run (top m hold) 9) ∧
    Ready (anchor m y) m hold := by
  have z := restore (x:=top m hold) (t:=9) (r:=m-10)
    (y:=join (m-9) y (run (top m hold) 9)) (fun i l => if_neg (by omega))
  refine ⟨z.1,?_⟩
  unfold Ready
  rw [same (x:=anchor m y) (y:=top m hold) (fun i l _ => z.2 0 (by decide) i (by omega))]
  exact topReady m hold

theorem western (e : Cap y (m-7)) (g : Below x (link m p y) m) :
    Below (run x 9) y (m-7) ∧ run x 9 (m-7)=act p (x m) := by
  have a := (ready m p y).below g
  obtain ⟨u,v⟩ := reaches m y
  have h : Below x (anchor m y) (m-7) := by
    intro i l
    rw [g i (by omega),link,join]
    split
    · rfl
    rename_i r
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-18+↑j := ⟨(i-(m-18)).toNat,by omega⟩
    rw [←word_bit (top m p) (m-18) (show j<18 by omega),
      ←word_bit (anchor m y) (m-18) (show j<18 by omega),topReady,v]
    have f : ∀a b : Bool,∀i : Fin 11,
        (plate (a,b)).testBit i.val=(plate hold).testBit i.val := by decide +kernel
    exact f p.1 p.2 ⟨j,by omega⟩
  refine ⟨?_,a.value⟩
  intro i l
  by_cases k : i<m-9
  · rw [a.shadow v h i l,u,join,if_pos k]
  have s := a.head
  unfold Cap at e s
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=m-7-2+↑j := ⟨(i-(m-7-2)).toNat,by omega⟩
  rw [←word_bit (run x 9) (m-7-2) (show j<2 by omega),
    ←word_bit y (m-7-2) (show j<2 by omega),s,e]

theorem recover (e : Cap y (m-7)) (p : Pair) (x : Row) :
    run (join m (link m p y) x) 9=join (m-7) y (east m p x) := by
  funext i
  conv => rhs; rw [join]
  split
  · rename_i l
    exact (western (p:=p) (x:=join m (link m p y) x) e
      (fun _ l => if_pos l)).1 i l
  rename_i l
  have u : ∀j≥m-18,join m (link m p y) x j=join m (top m p) x j := by
    intro j g
    rw [join,join,link,join,if_neg (show ¬j<m-18 by omega)]
  have h := Ruler.same u 9 (i-9) (by omega)
  rw [frame,frame,show i-9+↑(9:Nat)=i by omega] at h
  exact h

end Rule30.Cable.Duplex
