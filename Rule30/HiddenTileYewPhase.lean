import Rule30.HiddenTileYewChain

/-! The late arrival restores the requested upper packet but may
write a different value in the region reserved below it. Its exact
action there is an ordinary Rule 30 shift through the waiting time. -/
namespace Rule30.HiddenTile.Yew
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
open Ruler (frame)

def wait (n : Nat) := 101*(n+3)
def pause (n : Nat) (b : Bool) := if b then 0 else wait n
def closed (y : Row) : Row := fun i => if i< -1 then y i else bit (2+i)

variable {x y : Row} {b : Bool} {n w : Nat} {i : Int}

theorem delays (n : Nat) (b : Bool) : delay n b=delay n true+pause n b := by
  cases b <;> simp [delay,pause,wait] <;> omega

theorem shift (x : Row) (t : Nat) (a : Int) :
    view (frame x t) a=frame (view x a) t := by
  funext i
  rw [view,frame,frame,Fir.view_run,view,Int.add_assoc]

theorem Armed.phase (g : Armed x b n w y) :
    ∀i : Int,i≥ -1-↑w → view (frame (idle x (ray n)) (delay n true)) (ray n+1) i=closed y i := by
  intro i l
  rw [view,closed]
  split
  · rename_i q
    rw [←g.clasp.low (by have := delays n b;omega : delay n true≤delay n b) _ (by omega)]
    exact g.early _ l q
  rw [idle.high _ _ _ _ (by omega),stock]
  exact bit.same (by simp [ray,delay];omega)

theorem Armed.memo (g : Armed x b n w y) (l : -1-↑w≤i) (u : i< -1) :
    dock x n b i=frame (closed y) (pause n b) i := by
  rw [dock,view,g.clasp.low (Nat.le_refl _) _ (by omega),delays n b,Ruler.add,
    ←show view (frame (frame (idle x (ray n)) (delay n true)) (pause n b)) (ray n+1) i=
      frame (frame (idle x (ray n)) (delay n true)) (pause n b) (ray n+1+i) by rfl,shift]
  exact Ruler.same g.phase _ _ l

theorem closed.clock (y : Row) (w : Nat) (l : 2^w ∣ n+3) :
    ∀i : Int,i≥ -1-↑w → frame (closed y) (wait n) i=closed y i := by
  let z := view (closed y) 79
  have e : idle z (-80)=z := by
    funext i
    rw [idle]
    split
    · rfl
    unfold z
    rw [view,closed,if_neg (by omega),stock]
    exact bit.same (by omega)
  intro i h
  have a := idle.loop z (-80) l 0 (i-79) (by omega)
  rw [e,Ruler.origin,Nat.zero_add] at a
  unfold z at a
  rwa [←shift,view,view,show 79+(i-79)=i by omega] at a

end Rule30.HiddenTile.Yew
