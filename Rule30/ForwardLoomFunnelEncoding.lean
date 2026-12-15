import Rule30.ForwardLoomFunnelChallenge
import Rule30.WatchHeadCanalCode

/-! A finite row between the fixed 533-site wall and a blank
east. The input stores v first, then the independent block bits. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry

theorem Bridge.blank (s : Bridge) (k : Nat) (i : Int) (g : s.edge k+5<i) :
    s.initial k i=false := by
  have z := s.room k
  have l : ref.d≤i+s.offset k := by unfold Bridge.edge at g;omega
  have a : ref.d=1 := rfl
  have e : 6≤(i+s.offset k-1).toNat := by unfold Bridge.edge at g;omega
  rw [s.upperEq k i (by omega),ref.fixed _ _ l]
  change field (i+s.offset k)=_
  rw [show i+s.offset k=1+↑(i+s.offset k-1).toNat by omega,top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : Funnel.upper<2^6)
    (Nat.pow_le_pow_right (by decide) e))

def pack (d : Word → Bool → Int) (a : Word → Bool → Row) : Word → Word
  | [] => []
  | v::xs => List.ofFn fun i : Fin (d xs v).toNat => a xs v (1+↑i.val)

def wrap (d : Word → Bool → Int) (a : Word → Bool → Row) : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start _ := 1
  data := pack d a

def extent (xs : Word) (v : Bool) := (spec xs.length v).edge (shift xs)+5
def code := wrap extent board

theorem encode {q : Encoding} {w : Word} {x : Row} {d : Int} (start : q.start w=1)
    (left : q.left=Canal.wall) (right : q.right=⟨[false],by decide⟩)
    (h : q.data w=List.ofFn fun i : Fin d.toNat => x (1+↑i.val))
    (a : Canal.Lower x 0 0) (b : ∀i>d,x i=false) : q.row w=x := by
  funext i
  rw [Encoding.row,start,left,right,h]
  by_cases e : i<1
  · rw [if_pos e,Canal.wall_read]
    have g := a (1-i-1).toNat
    rw [show 0-↑(1-i-1).toNat=i by omega] at g
    exact g.symm
  rw [if_neg e]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · congr 1
    omega
  rw [b _ (by omega)]
  simp [Period.read]

theorem wrapped (d : Word → Bool → Int) (a : Word → Bool → Row) (xs : Word) (v : Bool)
    (l : Canal.Lower (a xs v) 0 0) (r : ∀i>d xs v,a xs v i=false) :
    (wrap d a).row (v::xs)=a xs v :=
  encode (q:=wrap d a) (w:=v::xs) (x:=a xs v) (d:=d xs v) rfl rfl rfl rfl l r

theorem encoded (xs : Word) (v : Bool) : code.row (v::xs)=board xs v :=
  wrapped extent board xs v (base xs v).1 ((spec xs.length v).blank (shift xs))

end Rule30.ForwardLoom.Funnel
