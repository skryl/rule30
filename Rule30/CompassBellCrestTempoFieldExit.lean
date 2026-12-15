import Rule30.CompassBellCrestTempoFieldArchive

/-!
Only the first seven pairs of the nine-cell packet are fixed. On
the last tick the low one masks the generated pulse. Thus the entire
western preimage can be chosen without knowing any input bit.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
open Turn (Present path pathStep)
open Restart (under realized)

def pin (t : Nat) := (0x6666 >>> (2*t))%4

theorem checked : (∀t : Fin 7, 2≤(path (9,packet) t.val).1 ∧
    (path (9,packet) t.val).2%4=pin t.val) ∧
    1≤(path (9,packet) 7).1 ∧ (path (9,packet) 7).2.testBit 0=true := by
  decide +kernel

def tone (b : Bool) (t : Nat) := if t=7 ∧ b then 3 else pin t

theorem masked (b : Bool) (t i : Nat) (y : Nat → Bool) :
    Restart.ladder (tone b t) y (i+1)=Restart.ladder (pin t) y (i+1) := by
  induction i with
  | zero =>
    by_cases l : t=7 ∧ b
    · rw [tone,if_pos l,l.1]
      rfl
    rw [tone,if_neg l]
  | succ i ih => rw [Restart.ladder,ih];rfl

theorem independent (b : Bool) (d t : Nat) (y : Nat → Bool) :
    Restart.rewind (tone b) t d y=Restart.rewind pin t d y := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    funext i
    simp only [Restart.rewind,ih,masked]

def paint (j : Int) (y : Row) : Row := fun i =>
  if i<j-9 then under pin (j-1) 8 y i else packet.testBit (i-(j-9)).toNat

variable {x y : Row} {j : Int}

def Fitted (x : Row) (j : Int) (y : Row) := ∀i<j,x i=paint j y i

theorem Fitted.last (h : Fitted x j y) : Strip x (j-9) 9 packet := by
  intro i hi
  rw [h _ (by omega),paint,if_neg (by omega),show (j-9+↑i-(j-9)).toNat=i by omega]

theorem Fitted.next (h : Fitted x j y) : ∀i<j-1,run x 8 i=y i := by
  let b := run x 7 (j-1)
  apply realized (t:=0) (d:=8) (c:=tone b)
  · intro i hi
    rw [run,h _ (by omega),paint,if_pos (by omega),under,under,independent]
  intro t ht
  have w : Present x (j-9) 0 (9,packet) := by rw [Present,Ruler.origin];exact h.last
  have f := pathStep w t
  rw [Present] at f
  rw [Nat.zero_add,show j-1-↑(8:Nat)-↑(0:Nat)=j-9 by omega]
  by_cases e : t<7
  · obtain ⟨u,v⟩ := checked.1 ⟨t,e⟩
    rw [tone,if_neg (by omega)]
    exact f.trim u v
  have z : t=7 := by omega
  subst t
  have a := (f 0 checked.2.1).trans checked.2.2
  intro i hi
  match i with
  | 0 => rw [a];cases b <;> rfl
  | 1 =>
    rw [Ruler.frame,show j-9+↑(1:Nat)+↑(7:Nat)=j-1 by omega]
    change b=_
    cases b <;> rfl

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
