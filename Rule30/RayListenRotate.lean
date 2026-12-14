import Rule30.RayListenPhase

/-!
Two consecutive observations at one ray give two literal data bits.
A visit exchanges their roles and independently masks them by a raw
operand and the parity of the delay. The delay cancels from the
second output, even when altering the operand changes that delay.
-/
namespace Rule30.Listen
open Ruler (frame)

def slots (x : Row) (j : Int) (t : Nat) : Pair :=
  (frame x t (j-2),frame x (t+1) (j-2))

def rotate (a b : Bool) (q : Pair) : Pair := (q.2 ^^ b,q.1 ^^ a)

variable {x y : Row} {j k : Int} {t n s m p : Nat}

theorem Visit.transfer (v : Visit x j t n) :
    slots x j (t+1+n)=rotate (frame x t (j+1)) (decide (n%2=1)) (slots x j t) := by
  have f := v.next_write.2
  have e := congrArg Prod.snd v.between.hold
  dsimp only [waitFor,data] at e
  have low := v.low
  unfold Available at low
  apply Prod.ext
  · exact e
  dsimp only [rotate,slots]
  rw [f,e,cell,write,low,Bool.false_or,Bool.or_false]
  exact (show ∀ a b c d : Bool,
    ((a ^^ b ^^ c) ^^ (b ^^ d ^^ c))=(a ^^ d) by decide) _ _ _ _

/-- No constraint on Z, on intervening data or on the two delays. -/
theorem delivered (v : Visit x j t n) (u : Visit y k s m)
    (matchW : frame x t (j-2)=frame y s (k-2))
    (opposite : frame x t (j+1)≠frame y s (k+1)) :
    frame x (t+1+n+1) (j-2)≠frame y (s+1+m+1) (k-2) := by
  have a := congrArg Prod.snd v.transfer
  have b := congrArg Prod.snd u.transfer
  dsimp only [slots,rotate] at a b
  rw [a,b,matchW]
  exact (show ∀ a b c : Bool, b≠c → (a ^^ b)≠(a ^^ c) by decide) _ _ _ opposite

/-- A physically high pair immediately to the right of the clock. -/
def live (x : Row) (j : Int) (t : Nat) := (frame x t (j+1) || frame x t (j+2))

theorem pulse (x : Row) (j : Int) (t : Nat) :
    frame x (t+1) j=(frame x t j ^^ live x j t) := Transit.West.tick ..

theorem falls (on : live x j t=true) (off : live x j (t+1)=false) :
    frame x t (j+1)=true ∧ frame x t (j+2)=true := by
  unfold live at on off
  rw [Transit.West.tick,Transit.West.tick,show j+1+1=j+2 by omega,
    show j+2+1=j+1+2 by omega] at off
  exact (show ∀ a b c d : Bool, (a || b)=true →
    (localRule a b c || localRule b c d)=false → a=true ∧ b=true by decide)
    _ _ _ _ on off

theorem live_next (ne : frame x t (j+1)≠frame x t (j+2)) :
    live x j (t+1)=true := by
  have on : live x j t=true :=
    (show ∀ a b : Bool, a≠b → (a || b)=true by decide) _ _ ne
  cases f : live x j (t+1) with
  | true => rfl
  | false => exact False.elim (ne ((falls on f).1.trans (falls on f).2.symm))

theorem Visit.apart (v : Visit x j t n) (ne : frame x t (j+1)≠frame x t (j+2)) :
    n=1 := by
  have nz : n≠0 := by
    intro z
    exact ne (((v.immediate).1 z).1.trans ((v.immediate).1 z).2.symm)
  have high : frame x (t+1) j=true := v.between 0 (by omega)
  by_cases l : 1<n
  · have b := v.between 1 l
    rw [pulse,high,live_next ne] at b
    contradiction
  omega

end Rule30.Listen
